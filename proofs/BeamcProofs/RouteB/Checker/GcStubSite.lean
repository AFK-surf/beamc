import BeamcProofs.RouteB.Checker.GcTgtRun
import BeamcProofs.RouteB.Checker.StubPass
import BeamcProofs.RouteB.Checker.StubStays

/-!
# GC-TGT: the machine's half at a branch into a cold stub (LV; x86-64)

A `Jcc` whose label is a cold stub's (T6) pushes one `Gc` step, whether the branch is taken or not, and the macro step
goes on to the label `back` the stub jumps to. `GcTgtWalk.gcTgt_walk` asks for the site (`GcTgtRun.SiteAt`):

* `site_id`: the branch not taken: only the pc moves, and every root is where it was;
* `site_grow`: a stack growth, taken: its row moves nothing and keeps the argument registers, its roots; the stub saves
  and moves nothing (`still`);
* `site_collect`: a `Yield` or `GcAlloc`, taken: the machine's pass through the stub (`StubPass.Pass`) is
  `segSound_gc_stub`'s run (`Taken`).

`stub_handed` is what the producer's call gives. The room a `GcAlloc` stub promises (`HeapPrem`, `rm > 0`) is a premise
of each (`prem`).
-/

namespace BeamcProofs.RouteB.Checker.GcStubSite

open Aeneas Aeneas.Std Result ControlFlow
open BeamcCore.CertCheck
open BeamcProofs.CertCheck.ApplyGc (ubS)
open BeamcProofs.CertCheck.ApplyGcSpec (GcOut)
open BeamcProofs.CertCheck.BarStepOnce (SegFwd)
open BeamcProofs.CertCheck.CallMove (restart)
open BeamcProofs.CertCheck.Coh (Coh)
open BeamcProofs.CertCheck.CsrSiteMach (HomesAt SavedOk csrSite_homeCsr)
open BeamcProofs.CertCheck.CutWalk
open BeamcProofs.CertCheck.FactDefs (NodeFacts)
open BeamcProofs.CertCheck.GcMachProd (CsrSite GcLive GcLiveAt GcSite)
open BeamcProofs.CertCheck.GcTgtWalk (gcOut_mid)
open BeamcProofs.CertCheck.HeapZoneOf (TermLane)
open BeamcProofs.CertCheck.LiveWalk (Cov)
open BeamcProofs.CertCheck.Region (Zones)
open BeamcProofs.CertCheck.SegprodGcInline (Framed)
open BeamcProofs.CertCheck.SegprodGcStub
open BeamcProofs.CertCheck.SegprodTrace
open BeamcProofs.CertCheck.WalkGcStep (HeapPrem Slots8)
open BeamcProofs.CertCheck.ZonesIn (ZonesIn zonesIn_collect)
open BeamcProofs.RouteB.Checker.Callee (homeCsr)
open BeamcProofs.RouteB.Checker.GcTgtRun
open BeamcProofs.RouteB.Checker.MidState (movePc)
open BeamcProofs.RouteB.Checker.OpenTgtOf
open BeamcProofs.RouteB.Checker.Walk (WState)
open BeamcProofs.SsaSym.W
open BeamcProofs.Spec FullMachine
open BeamcProofs.Sim
open BeamcProofs.Sim.MachEv (Arch)

variable {World : Type}

/-! ## Facts of the producer and the machine the sites read -/

/-- **A stub's row roots are 8 bytes wide.** -/
theorem stub_row_roots_slots8 {mf : BeamcCore.Mach.mach.PhysMachFunction} {ar ar' : Arena} {safepoint : U32}
    {sp : I64} {slots : alloc.vec.Vec I32} {roots : alloc.vec.Vec opt_verify.seg.Loc}
    (h : mach_verify.segprod.stub_row_roots mf ar safepoint sp slots = ok (roots, ar')) (ad : U32) (w : U8)
    (hm : opt_verify.seg.Loc.Mem ad w ∈ roots.val) : w = 8#u8 := by
  by_cases hl : safepoint.val < mf.safepoints.val.length
  · exact ((stub_row_roots_spec h).2 hl _ hm).1.1
  · -- a row that is not there gives the root `Reg NONE` alone
    exfalso
    have none1 : ∀ rs : alloc.vec.Vec opt_verify.seg.Loc,
        alloc.vec.Vec.push (alloc.vec.Vec.new opt_verify.seg.Loc)
          (opt_verify.seg.Loc.Reg opt_verify.seg.NONE) = ok rs → opt_verify.seg.Loc.Mem ad w ∉ rs.val := by
      intro rs hrs hin
      rw [BeamcProofs.Ssa.push_ok _ _ _ hrs] at hin
      simp at hin
    unfold mach_verify.segprod.stub_row_roots at h
    obtain ⟨b, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    split at h
    · split at h
      · obtain ⟨rs, hrs, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
        have e := Result.ok_injective h
        simp only [Prod.mk.injEq] at e
        obtain ⟨rfl, rfl⟩ := e
        exact none1 _ hrs hm
      · simp only [lift, bind_ok, alloc.vec.Vec.len] at h
        split at h
        · obtain ⟨rs, hrs, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
          have e := Result.ok_injective h
          simp only [Prod.mk.injEq] at e
          obtain ⟨rfl, rfl⟩ := e
          exact none1 _ hrs hm
        · obtain ⟨ms, hms, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
          obtain ⟨hi, -⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hms
          rw [BeamcProofs.CertCheck.SegprodGcInline.cast_usize_u32] at hi
          exact hl hi
    · obtain ⟨rs, hrs, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      have e := Result.ok_injective h
      simp only [Prod.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      exact none1 _ hrs hm

section Callers
open BeamcProofs.Sim.MachEv
open BeamcProofs.Sim.F0 (saveBytes)
open BeamcProofs.RouteB.Checker.Callee
open BeamcProofs.CertCheck.SegprodGcStubMach (callerRoots)

/-- **The callers' roots lie above this frame's save area's start**: a caller's slot above the whole frame, a saved
register of a caller in a caller's frame or in this frame's save area. -/
theorem callerRoots_above {arch : Arch} {prog : MachEv.Prog} (lay : SaveLayout arch) (c : FrameCert arch prog)
    {s : MachEv.State World} (g : ChainUp arch prog s) : ∀ l ∈ callerRoots arch prog s, ∀ a, l = Loc.slot a →
      (s.m.regs arch.spReg).toNat + (prog.frameSize s.func - saveBytes arch prog s.func) ≤ a.toNat := by
  have ht := s.stackTop.isLt
  intro l hl a e
  subst e
  unfold callerRoots at hl
  obtain ⟨⟨fr, j⟩, hz, hl⟩ := List.mem_flatMap.mp hl
  obtain ⟨x, hx, ha⟩ := List.mem_map.mp hl
  have hm : fr ∈ s.frames := List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp hz)
  obtain ⟨h1, h2⟩ := chain_mem g.2 fr hm
  cases x with
  | slot off =>
    simp only [frameLoc, Loc.slot.injEq] at ha
    subst ha
    cases hr : prog.stackRoots fr.func fr.retOp with
    | none => rw [hr] at hx; simp at hx
    | some rs =>
      rw [hr] at hx
      have := c.slots _ _ rs hr _ (by simpa using hx) off rfl
      rw [toNat_add_ofNat (by rw [toNat_add_ofNat (by omega)]; omega), toNat_add_ofNat (by omega)]
      omega
  | reg r =>
    simp only [frameLoc] at ha
    split at ha
    · rename_i b hb
      simp only [Loc.slot.injEq] at ha
      subst ha
      obtain ⟨gb, hgb, hs⟩ := List.exists_of_findSome?_eq_some hb
      obtain ⟨-, h4⟩ := younger_in g hgb
      obtain ⟨o, rfl, ho0, ho, -⟩ := saveSlot_in lay c hs
      rw [toNat_add_ofNat (by omega)]
      simp only [youngerFrames, List.mem_append, List.mem_map, List.mem_reverse] at hgb
      rcases hgb with ⟨fr', hfr', rfl⟩ | hgb
      · obtain ⟨h5, h6⟩ := chain_mem g.2 fr' (List.mem_of_mem_take hfr')
        simp only
        rw [toNat_add_ofNat (by omega)]
        omega
      · split at hgb
        · simp only [List.mem_singleton] at hgb
          subst hgb
          simp only at ho0 ⊢
          omega
        · simp at hgb
    · simp at ha

end Callers

/-- **`CsrSite` where only the pc moved.** -/
theorem csrSite_same {arch : Arch} {P : MachEv.Prog} {s : MachEv.State World} {en : Bool} {Zn : Zones} {ar1 : Arena}
    {st1 st' : certcheck_mach.MState} {PE : WEnv → Prop} {saved : Slice opt_verify.seg.Loc}
    (hm : HomesAt arch P s en Zn ar1 st1 PE) :
    CsrSite Zn (Reads.ofState s.m) (Reads.ofState s.m) (homeCsr arch P s) en saved ar1 st1 st' PE where
  reg e _ k _ hid hnone _ := by
    have hv : e.1.val = k.val := by rw [hid]; simp
    have hr : BeamcProofs.CertCheck.CsrSiteMach.RegHome arch P s e.1.val := by
      by_cases hcsr : e.1.val ∈ arch.csrs
      · exact (hm.reg e.1 hcsr).mp hnone
      · exact BeamcProofs.CertCheck.CsrSiteMach.regHome_of_not_csr hcsr
    rw [← hv, BeamcProofs.CertCheck.CsrSiteMach.homeCsr_reg hr]
    rfl
  home E ρ φ hc hP e _ r hr hne _ := by
    obtain ⟨h256, hent, hsl⟩ := hm.slot E ρ φ hc hP r e.1 hr hne
    have hv : (UScalar.cast .U8 r : U8).val = r.val := by
      simp [UScalar.cast_val_eq]; omega
    rw [hv, BeamcProofs.CertCheck.CsrSiteMach.homeCsr_slot (a := ρ e.1.val) hent hsl]
    rfl

/-! ## The producer's call -/

section Producer
variable {W : SegCalls} {ci : Usize} {s : opt_verify.seg.Segment} {y y' : WState} {a : SymStep}
  {c : Call W.mf W.sigs W.atoms} {sp rm : U32} {ro ke : alloc.vec.Vec opt_verify.seg.Loc}

/-- **What the producer's call gives at a cold stub's `Gc` step**: the stub, the room, the roots, where the branch not
taken goes on, and where the walk does. -/
structure StubStep (W : SegCalls) (ci : Usize) (y y' : WState) (c : Call W.mf W.sigs W.atoms) (l sp rm : U32)
    (ro ke : alloc.vec.Vec opt_verify.seg.Loc) (sb : mach_verify.segprod.Stub) : Prop where
  stub : mach_verify.segprod.stub_at c.pB W.mf l = ok (some sb)
  step_ok : ∃ o, c.r = .Ok o
  sp_eq : sp = sb.sp
  room : mach_verify.segprod.heap_room c.pB W.mf c.pos sb = ok rm
  roots : StubRoots c.pB W.mf c.arB c.arA c.sp sb ro ke
  slotsOk : mach_verify.segprod.stub_slots_ok W.mf sb = ok true
  pushed : ∃ j b, c.pB.steps.val.length ≤ j ∧ c.pA.steps.val[j]? = some b ∧ b.kind = .Gc sp ro ke rm
  row : sb.collects = true → sb.sp ≠ opt_verify.seg.NONE ∧ sb.sp.val < W.mf.safepoints.val.length
  goes : GoesOnAt W.mf.ops.val c.pos.val sb.back
  next : (∃ q, c.r = .Ok (.Goto q)) ∧ LastOf c y.2.2.1.step.val ∨
    c.r = .Ok .Done ∧ W.C ci y'.2.2.1.step.val = some c ∧
      ∃ e, mach_verify.segprod.cut_of c.pB sb.back = ok e ∧ e ≠ opt_verify.seg.NONE

theorem stub_handed (S : StepTo W ci s y y' a c) (I : Inv W.mf W.sigs W.atoms W.p0 s.steps.val W.arF (W.C ci))
    (sf : SegFwd s) (hk : a.kind = .Gc sp ro ke rm) {cond : beamc_core.mach.Cond} {l : U32} (ho : c.op = .Jcc cond l) :
    ∃ sb, StubStep W ci y y' c l sp rm ro ke sb := by
  obtain ⟨sb, hst, hcase⟩ := BeamcProofs.RouteB.Checker.EventTgt.jcc_event S I sf ho
  -- a step at the call is one the call pushed
  have nst : ∀ k ws, c.r ≠ .Ok (.Step k ws) := by
    rcases BeamcProofs.CertCheck.JccSteps.call_shape c ho with ⟨-, h, -⟩ | ⟨h, -⟩
    · exact h
    · intro k ws e
      rw [h] at e
      cases e
  have pushed : ∀ {j : Nat} {x : SymStep}, s.steps.val[j]? = some x → W.C ci j = some c →
      c.pB.steps.val.length ≤ j ∧ ∃ b, c.pA.steps.val[j]? = some b ∧ Same b x := by
    intro j x hx hcx
    obtain ⟨c1, h1, o, -⟩ := I.get j x hx
    rw [hcx] at h1
    cases h1
    cases o with
    | stepped h _ _ _ => exact absurd h (nst _ _)
    | inCall lo hb same _ => exact ⟨lo, _, hb, same⟩
  have hnext : (∃ q, c.r = .Ok (.Goto q)) ∧ LastOf c y.2.2.1.step.val ∨
      c.r = .Ok .Done ∧ W.C ci y'.2.2.1.step.val = some c ∧
        ∃ e, mach_verify.segprod.cut_of c.pB sb.back = ok e ∧ e ≠ opt_verify.seg.NONE := by
    rcases hcase with ⟨q, hr⟩ | ⟨hc', a', ha', hk'⟩
    · exact .inl ⟨⟨q, hr⟩, lastOf_stub S I ho hst hr⟩
    · obtain ⟨lo, b, hb, same⟩ := pushed ha' hc'
      have hbk : b.kind = .End := by
        have h := same.1
        rw [hk'] at h
        exact kind_of_skel h.symm (fun _ _ _ h => by cases h)
      obtain ⟨hd, l', _, e, _, hl, -, -, -, hcut, ⟨hne, -⟩, -⟩ := BeamcProofs.CertCheck.JccSteps.jcc_end c ho lo hb hbk
      refine .inr ⟨hd, hc', e, ?_, hne⟩
      rcases hl with ⟨h, -⟩ | ⟨sb1, h, el, -⟩
      · rw [hst] at h
        cases Result.ok_injective h
      · rw [hst] at h
        cases Result.ok_injective h
        rw [← el]
        exact hcut
  obtain ⟨o, hr⟩ : ∃ o, c.r = .Ok o := by
    rcases hnext with ⟨⟨q, h⟩, -⟩ | ⟨h, -⟩
    · exact ⟨_, h⟩
    · exact ⟨_, h⟩
  have h := c.eq
  rw [hr, ho] at h
  obtain ⟨hj, -, -⟩ := BeamcProofs.CertCheck.SegprodTrace.one_op_jcc_stub hst (by rw [c.atOp, ho]) (by simp) h
  obtain ⟨roots, kept, ⟨q, -, -, sg, hsg, room, hroom, hsk, uniq⟩, hroots, hsok, hrow, hgo⟩ := jcc_stub_gc hst hj
  -- the walk's step is that one
  obtain ⟨lo, b, hb, same⟩ := pushed S.at_ S.call
  have hbk : b.kind = .Gc sp ro ke rm := by
    have h := same.1
    rw [hk] at h
    exact skel_gc h
  have new := And.intro lo (And.intro hb hbk)
  have e := uniq _ b lo hb ⟨_, _, _, _, hbk⟩
  rw [e, hsg] at hb
  cases hb
  rw [hsk] at hbk
  injection hbk with e1 e2 e3 e4
  subst e2
  subst e3
  subst e4
  exact ⟨sb, hst, ⟨o, hr⟩, e1.symm, hroom, hroots, hsok, ⟨_, _, new⟩, hrow, hgo, hnext⟩

/-- A stub's root slots are 8 bytes wide. -/
theorem StubStep.slots8 {l : U32} {sb : mach_verify.segprod.Stub} (h : StubStep W ci y y' c l sp rm ro ke sb) :
    Slots8 (alloc.vec.Vec.deref ro) := by
  intro ad w hm
  rw [BeamcProofs.Ssa.deref_val] at hm
  obtain ⟨rr, -, ⟨-, hrr, -⟩, ⟨-, hg⟩ | ⟨hn, more, hmore, sub, -⟩⟩ := h.roots
  · exact BeamcProofs.CertCheck.SegprodSound.gc_roots_slots8 hg ad w hm
  · rcases sub _ hm with h1 | h1
    · obtain ⟨_, _, _, e, -⟩ := hrr _ h1
      cases e
    · exact stub_row_roots_slots8 hmore ad w h1

/-- **The producer places the collection where the frame is right** (`Framed`), when no root is `Reg NONE`. -/
theorem StubStep.framed {l : U32} {sb : mach_verify.segprod.Stub} (h : StubStep W ci y y' c l sp rm ro ke sb)
    (noNone : opt_verify.seg.Loc.Reg opt_verify.seg.NONE ∉ ro.val) (small : opt_verify.seg.NONE ∉ sb.regs.val) :
    Framed W.mf sp c.sp := by
  by_contra hf
  rw [h.sp_eq] at hf
  obtain ⟨rr, -, -, ⟨hn, hg⟩ | ⟨hn, more, hmore, -, -, back⟩⟩ := h.roots
  · have e := (BeamcProofs.CertCheck.SegprodGcInline.gc_roots_refused hg (.inl (by rw [← hn]; exact hf))).1
    rw [e] at noNone
    exact noNone (List.mem_singleton_self _)
  · exact noNone (back _ small (stub_row_roots_unframed hmore hf))

end Producer

/-! ## The walk at the step -/

section At
variable {X : CutCtx World} {W : SegCalls} {ci : Usize} {pin : EntryPin} {ma : BeamcProofs.SsaSym.W.Openings}
  {σt σt' : MachEv.State World} {s : opt_verify.seg.Segment} {choices : Slice U32} {y : WState}
  {psT ps' : certcheck_mach.path_check.P} {ar ar2 : Arena} {st st2 : certcheck_mach.MState}
  {cur cur2 : certcheck_mach.Cursor} {k : U32} {a : SymStep} {cl : Call W.mf W.sigs W.atoms} {sp rm : U32}
  {ro ke : alloc.vec.Vec opt_verify.seg.Loc}
  (H : GcAt X W ci pin ma σt σt' s choices y psT ps' ar ar2 st st2 cur cur2 k a cl sp rm ro ke)
include H

/-- **The walk's offset is the branch's.** -/
theorem sp_jcc {cond : beamc_core.mach.Cond} {l : U32} (ho : cl.op = .Jcc cond l) :
    σt.func = X.func ∧ σt.m.regs Arch.x86.spReg = pin.sp + cl.sp.bv ∧
      BeamcProofs.RouteB.E2.EnterInv W.mf.frame_size.val σt cl.sp.val ∧
      BeamcProofs.RouteB.E2.Unent (X.prog.saved Arch.x86 X.func) σt cl.sp.val := by
  have nT : ¬ TailRes W cl := by
    exact fun t => t.2.1.ne_jcc _ _ ho
  have nE : ¬ EdgeStep W cl y.2.2.1.step.val := by
    rintro ⟨hr, -, b, hb, hbk⟩
    obtain ⟨c1, hc1, o, -⟩ := H.inv.get _ _ H.step.at_
    rw [H.step.call] at hc1
    cases hc1
    cases o with
    | stepped hst _ _ _ => rw [hr] at hst; cases hst
    | inCall _ hb' same _ =>
      rw [hb] at hb'
      cases hb'
      have h := same.1
      rw [hbk, H.kind] at h
      cases h
  obtain ⟨hf, -, c1, d, -, -, hc1, pos, -, hsp, hen, hun⟩ := H.pos
  rw [H.step.call] at hc1
  cases hc1
  have hd : cl.sp = d := by
    rcases pos with ⟨h, -⟩ | h | h
    · exact BeamcProofs.CertCheck.OpenTgt.absorb_offset h
    · exact absurd h.1 nT
    · exact absurd h.1 fun h0 => h0.elim nE fun hCl => by
        obtain ⟨hd, -, -, b, -, hb, hkb, -⟩ := hCl
        obtain ⟨-, b', hb', same⟩ := BeamcProofs.RouteB.Checker.EmptyInner.pushed_step H.inv
          (fun _ _ hr' => by rw [hd] at hr'; cases hr') H.step.at_ H.step.call
        rw [hb] at hb'; cases hb'
        have := same.1
        rw [hkb, H.kind] at this; cases this
  subst hd
  rw [H.x86] at hun
  rw [(H.inv.lp _ _ H.step.call).2.ri, H.ri.1] at hsp
  exact ⟨hf, hsp, hen, hun.resolve_right fun h => h.elim (by rw [ho]; exact id) fun t => nT t.1⟩

/-- **The walk reads the machine as it is** at the branch and where it goes on. -/
theorem seen_jcc {cond : beamc_core.mach.Cond} {l : U32} (ho : cl.op = .Jcc cond l) {sb : mach_verify.segprod.Stub}
    (B : StubStep W ci y (restart ar2 st2 cur2) cl l sp rm ro ke sb) :
    seen X W ci σt y = σt ∧
      seen X W ci σt' (ar2, st2, cur2, certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true) = σt' := by
  obtain ⟨o, hr⟩ := B.step_ok
  have g : BeamcProofs.CertCheck.ClobEff.GcCall cl := .inr ⟨cond, l, sb, o, ho, B.stub, hr⟩
  rcases B.next with ⟨-, last⟩ | ⟨-, hc', -⟩
  · exact H.seen_eq g last
  · refine ⟨BeamcProofs.CertCheck.ClobEff.seen_gc H.step.call g, if_neg ?_⟩
    rintro ⟨c2, h2, ⟨-, h, -⟩, -⟩
    have e : W.C ci (restart ar2 st2 cur2).2.2.1.step.val = some c2 := h2
    rw [hc'] at e
    cases e
    exact h.ne_jcc _ _ ho

/-- **The CSRs' homes at a cold stub's collection**, at any op of the function reached with nothing but the pc moved. -/
theorem homes_jcc {cond : beamc_core.mach.Cond} {l : U32} (ho : cl.op = .Jcc cond l) (framed : Framed W.mf sp cl.sp)
    (pc : Nat) {Zn : Zones} {ar1 : Arena} {st1 : certcheck_mach.MState} (fa : BeamcProofs.CertCheck.Walk.Facts ar1)
    (tab : BeamcProofs.CertCheck.CsrHomesAt.HomesTab X.abi.csr_slots.val (ar1, st1)) (eC : Nat → BitVec 64)
    (npin : Nat → Option (BitVec 64)) :
    HomesAt Arch.x86 X.prog (movePc σt pc) (sp != ssa_sym.sym.NONE) Zn ar1 st1
      (CutEnvV X eC pin ma Zn npin y psT) := by
  have at' := sp_jcc H ho
  unfold Framed at framed
  by_cases hn : sp = opt_verify.seg.NONE
  · rw [if_pos hn] at framed
    have e : (sp != ssa_sym.sym.NONE) = false := by
      rw [none_eq, hn]
      exact bne_self_eq_false _
    rw [e]
    exact H.homes_unentered at' (by rw [framed]; rfl) pc fa tab eC npin
  · rw [if_neg hn] at framed
    have e : (sp != ssa_sym.sym.NONE) = true := by
      rw [none_eq]
      exact bne_iff_ne.mpr hn
    rw [e]
    exact H.homes_framed at' (framed.imp_left fun h h0 => h (IScalar.eq_of_val_eq (by simpa using h0))) pc fa tab eC
      npin

end At

/-! ## Nothing moved -/

/-- **`GcSite` where no register, no memory word and no term moved** (`g = id`). -/
theorem gcSite_same {Zn Zn' : Zones} {R : Reads} {hv : HeapView}
    {vn : Nat → Option (BeamcCore.Opt.ssa.ValType × FullVal)} {roots saved : Slice opt_verify.seg.Loc} {ar1 : Arena}
    {st1 st' : certcheck_mach.MState} {csrW : Nat → BitVec 64} {en : Bool} {PE PE' : WEnv → Prop}
    (heapZone : ∀ E ρ φ, Coh Zn R ar1 st1 E ρ φ → PE E → E.valNode = vn → Cov E.live ar1 st1 → E.view.Le hv →
      BeamcProofs.CertCheck.SegprodGcSite.HeapZone Zn' ar1 st1 st' E ρ id)
    (cursor : ∀ E ρ φ, Coh Zn R ar1 st1 E ρ φ → PE E → E.valNode = vn → Cov E.live ar1 st1 → E.view.Le hv →
      ∀ b k w, 0 < w.val → certcheck_mach.cursor_region_of st' b k w = ok certcheck_mach.RG_CURSOR →
        b ∈ st1.ctx_slots.val → b.val < ar1.nodes.val.length →
        (BeamcProofs.CertCheck.GcMachProd.relocW (BeamcProofs.RouteB.Checker.MachInv.wArena ar1) E id ρ b.val + k.bv).toNat + w.val ≤ 2 ^ 64 ∧
        Zn'.cursor (BeamcProofs.CertCheck.GcMachProd.relocW (BeamcProofs.RouteB.Checker.MachInv.wArena ar1) E id ρ b.val + k.bv).toNat w.val)
    (csr : CsrSite Zn R R csrW en saved ar1 st1 st' PE)
    (frame : ∀ E ρ φ, Coh Zn R ar1 st1 E ρ φ → PE E → BeamcProofs.CertCheck.Walk.Pinned pin ar1.nodes.val.length ρ → E.valNode = vn → Cov E.live ar1 st1 → E.view.Le hv →
      PE' { E with view := hv, epoch := st'.epoch.val, csr := fun k => some (csrW k), live := GcLiveAt en R roots ar1 E ρ })
    (zStack : Zn'.stack = Zn.stack) (zCtx : Zn'.ctx = Zn.ctx) :
    GcSite Zn Zn' R R hv hv (pin := pin) vn roots saved ar1 st1 st' csrW en PE PE' where
  move E ρ φ coh hP hpin evn cv le :=
    ⟨id, hv, .refl hv, frame E ρ φ coh hP hpin evn cv le, fun _ => ⟨fun _ => rfl, fun _ _ h => FullRepr.mono le h⟩,
      fun _ _ => rfl,
      fun _ _ => ⟨fun _ => rfl, fun _ h => h⟩,
      fun _ _ _ => ⟨fun _ => rfl, fun _ h => h⟩, fun _ _ _ h => FullRepr.mono le h,
      heapZone E ρ φ coh hP evn cv le,
      cursor E ρ φ coh hP evn cv le⟩
  keptReg _ _ _ _ _ := rfl
  csr := csr
  ctxXKeep _ _ _ _ _ _ _ _ := rfl
  stack := zStack
  ctx := zCtx

section Site
variable {X : CutCtx World} {W : SegCalls} {ci : Usize} {pin : EntryPin} {ma : BeamcProofs.SsaSym.W.Openings}
  {σt σt' : MachEv.State World} {s : opt_verify.seg.Segment} {choices : Slice U32} {y : WState}
  {psT ps' : certcheck_mach.path_check.P} {ar ar2 : Arena} {st st2 : certcheck_mach.MState}
  {cur cur2 : certcheck_mach.Cursor} {k : U32} {a : SymStep} {cl : Call W.mf W.sigs W.atoms} {sp rm : U32}
  {ro ke : alloc.vec.Vec opt_verify.seg.Loc}
  {Vo : (Nat → Option (BeamcCore.Opt.ssa.ValType × FullVal)) → (Nat → Option (BitVec 64)) → Prop}

/-- **The room a step's zone has**, as `SiteAt` asks it (`HeapPrem`), at the zones `zonesOf` gives the state after. -/
def Prem (X : CutCtx World) (σt' : MachEv.State World) (rm : U32) (ar : Arena) (st : certcheck_mach.MState)
    (ro ke : alloc.vec.Vec opt_verify.seg.Loc) (ps' : certcheck_mach.path_check.P) (y : WState) (R : Reads) (en : Bool)
    (Zn' : Zones) : Prop :=
  ∀ saved ar1 st1 ar3 st3, GcOut R ps'.lits y.1 y.2.1 (alloc.vec.Vec.deref ro) (alloc.vec.Vec.deref ke) rm en saved
      ar1 st1 ar3 st3 ar st →
    (st1.heap_reg != ssa_sym.sym.NONE) = true → rm > 0#u32 → ∀ i6 st4,
      certcheck_mach.reg_get ar3 st3 st1.heap_reg = ok (i6, ar, st4) → HeapPrem Zn' (Reads.ofState σt'.m) ar st4 st

/-- The zones of the state after a cold stub's step. -/
def zonesAfter (X : CutCtx World) (σt' : MachEv.State World) (sep : MachEv.Separated Arch.x86 X.mabi σt')
    (osep : MachEv.OffSeparated X.mabi X.prog σt') : Zones :=
  BeamcProofs.CertCheck.ZonesOf.zonesOf Arch.x86 X.mabi X.prog σt' sep osep (σt'.m.regs Arch.x86.heapReg).toNat
    sep.2.2.2.1 sep.1

/-- A step that keeps no register: the walk's kept list names the CSRs, SP and `ctx` alone. -/
theorem savedOk_nil {sv kept : alloc.vec.Vec opt_verify.seg.Loc} (hk : kept.val = [])
    (h : certcheck_mach.with_csrs (alloc.vec.Vec.deref kept) = ok sv) :
    ∀ r : U32, certcheck_mach.loc_in (alloc.vec.Vec.deref sv) (.Reg r) = ok true → SavedOk Arch.x86 r.val := by
  intro r hr
  rcases BeamcProofs.CertCheck.SegprodGcStubMach.with_csrs_mem h _
    (by simpa [alloc.vec.Vec.deref] using BeamcProofs.CertCheck.SegprodGcInline.loc_in_reg hr) with h | ⟨r', e, h⟩
  · simp [alloc.vec.Vec.deref, hk] at h
  · cases e
    exact .inl h

set_option maxHeartbeats 1000000 in
/-- **The site of a branch not taken**: only the pc moved. -/
theorem site_id (H : GcAt X W ci pin ma σt σt' s choices y psT ps' ar ar2 st st2 cur cur2 k a cl sp rm ro ke)
    {cond : beamc_core.mach.Cond} {l : U32} (ho : cl.op = .Jcc cond l) {sb : mach_verify.segprod.Stub}
    (B : StubStep W ci y (restart ar2 st2 cur2) cl l sp rm ro ke sb) (framed : Framed W.mf sp cl.sp) {q : Nat}
    (moved : σt' = movePc σt q) (eC : Nat → BitVec 64) (nf : ∀ vn npin, Vo vn npin → NodeFacts y.1 y.2.1 vn)
    (tl_of : ∀ vn npin, Vo vn npin → ∀ (t u : U32), y.1.nodes.val[t.val]? = some (.Val u) →
      X.f.val_types.val[u.val]? = some .Term → ∀ ty x, vn t.val = some (ty, x) → ty = .Term)
    (low : σt.stackLo.toNat ≤ (σt.m.regs Arch.x86.spReg).toNat)
    (hrow : sb.sp ≠ opt_verify.seg.NONE → sb.sp.val < W.mf.safepoints.val.length)
    (slotOk : ∀ (x0 : beamc_core.abi.StackMapRoot) (hspn : sb.sp ≠ opt_verify.seg.NONE),
      x0 ∈ (W.mf.safepoints.val[sb.sp.val]'(hrow hspn)).roots.val → x0.loc_kind = .StackSlot → 0 ≤ x0.reg_or_slot.val →
        (σt.m.regs Arch.x86.spReg).toNat + x0.reg_or_slot.val.toNat + 8 ≤ σt.stackTop.toNat)
    (prem : ∀ sep osep, Prem X σt' rm ar st ro ke ps' y (Reads.ofState σt.m) (sp != ssa_sym.sym.NONE)
      (zonesAfter X σt' sep osep)) :
    SiteAt X W ci eC pin ma σt σt' y psT ps' ar ar2 st st2 cur2 sp rm ro ke Vo := by
  obtain ⟨sn, sn'⟩ := seen_jcc H ho B
  have sep := H.sep
  unfold SiteAt
  rw [sn, sn']
  rw [H.x86] at sep ⊢
  subst moved
  intro Zn vn npin vo hz
  obtain ⟨hz', zst, zct⟩ := zonesIn_collect (arch := Arch.x86) (prog := X.prog) (hz.congr rfl rfl rfl rfl rfl rfl :
    ZonesIn X.mabi (movePc σt q) Zn) sep H.osep sep.2.2.2.1 sep.1 rfl rfl rfl
  have zone := BeamcProofs.CertCheck.HeapZoneOf.zone_heapView sep H.osep sep.2.2.2.1 sep.1 (Nat.le_refl _)
  let mv : Nat → Option (BitVec 64) :=
    BeamcProofs.RouteB.Checker.GcTgtRun.gcSlotMv pin.sp (Reads.ofState (movePc σt q).m) ar st
  refine ⟨_, mv, hz', fun x w hmv => ?_, .inl rfl, zone, fun saved ar1 st1 ar3 st3 out tl ub =>
    ⟨⟨homeCsr Arch.x86 X.prog (movePc σt q), ?_⟩,
      fun ad hm => (H.base out (nf vn npin vo)).2.2.2.2.2.2 ad 8#u8 hm,
      ?_,
      prem sep H.osep saved ar1 st1 ar3 st3 out⟩⟩
  · obtain ⟨e1, e2, -⟩ := BeamcProofs.CertCheck.CutWalk.gc_event_same (Reads.ofState (movePc σt q).m) H.event
    have g := BeamcProofs.RouteB.Checker.GcTgtRun.gcSlotMv_forced H.facts.1 hmv
    exact ⟨by rw [e2]; exact g.1, fun E ρ φ hc hsp => g.2 E ρ φ (by rw [← e1, ← e2]; exact hc) hsp⟩
  · obtain ⟨fa1, fa3, -, tab, tagV, sizeV, tree⟩ := H.base out (nf vn npin vo)
    have hm := homes_jcc H ho framed q (Zn := Zn) fa1 tab eC npin
    refine gcSite_same (R := Reads.ofState (movePc σt q).m) ?_ ?_ (csrSite_same hm)
      (H.opens out (nf vn npin vo) ub B.slots8 (fun q x h => (zone q x h).2)
        (fun E ρ φ coh hP hpin evn cvE vle => BeamcProofs.RouteB.Checker.GcTgtRun.movedTerm_of_gcOut out H.event H.facts H.below
          H.cov H.hMv H.pendBelow (nf vn npin vo) (tl_of vn npin vo) coh hP hpin evn cvE vle (fun _ _ _ hx => hx) mv
          (fun u hunc t x hm_in hge hrep =>
            ⟨BeamcProofs.RouteB.Checker.GcTgtRun.gcSlotMv_eq_of_gcOut out H.facts coh hP.1.1.2.1 u t hunc hm_in hge, hrep⟩)
          (BeamcProofs.RouteB.Checker.GcTgtRun.moved_word_eq_of_gcOut out H.below H.cov H.hMv H.facts)
          (BeamcProofs.RouteB.Checker.GcTgtRun.slot_fresh_of_gcOut out H.below H.cov H.facts))) zst zct
    · intro E ρ φ coh hP evn cv le
      subst evn
      exact BeamcProofs.CertCheck.HeapZoneOf.heapZone_of_out out B.slots8 tree fa3.2.2.1 fa3.2.2.2.1 fa3.1 coh cv tl
        (fun _ _ => rfl) (fun _ => ⟨fun _ => rfl, fun _ _ h => FullRepr.mono le h⟩)
        (fun _ _ _ h => ⟨rfl, FullRepr.mono le h⟩) (fun _ _ _ _ h => ⟨rfl, FullRepr.mono le h⟩) zone
        tagV sizeV H.hMv
    · intro E ρ φ coh _ _ _ _ b k w hw hcr hb _
      exact (cursor_false_of_sep coh hz H.sep0 hw hcr hb).elim
  · intro E ρ φ coh hP _ e _ he8 ⟨ad, hm_ro, hg_ad⟩
    obtain ⟨fa1, -⟩ := H.base out (nf vn npin vo)
    obtain ⟨p01, -⟩ := gcOut_mid out
    obtain ⟨gA, noA⟩ := H.grows
    have pinSp : (movePc σt q).m.regs Arch.x86.spReg = E.spEntry + cl.sp.bv := by
      have e' : E.spEntry = pin.sp := hP.1.1.2.1
      rw [e']; exact (sp_jcc H ho).2.1
    obtain ⟨rr, -, split, hg⟩ := B.roots
    rcases hg with ⟨hsp0, hgc⟩ | ⟨hspn, more, hmr, hsub, -, -⟩
    · have h0 : cl.sp = 0#i64 := by unfold Framed at framed; rwa [if_pos (B.sp_eq.trans hsp0)] at framed
      have hroots := (BeamcProofs.CertCheck.SegprodGcInline.gc_roots_args hgc h0).1
      rw [BeamcProofs.Ssa.deref_val, hroots] at hm_ro
      simp [BeamcProofs.CertCheck.SegprodGcInline.argLocs] at hm_ro
    · have hmore : opt_verify.seg.Loc.Mem ad 8#u8 ∈ more.val := by
        rw [BeamcProofs.Ssa.deref_val] at hm_ro
        rcases hsub _ hm_ro with hrr | hmo
        · obtain ⟨_, _, _, e_reg, _⟩ := split.2.1 _ hrr; cases e_reg
        · exact hmo
      obtain ⟨-, hsr_spec⟩ := BeamcProofs.CertCheck.SegprodGcStub.stub_row_roots_spec hmr
      have hl_sp : sb.sp.val < W.mf.safepoints.val.length := hrow hspn
      obtain ⟨-, x0, hx0, hk0, h0x, off0, ar0', ar0'', hadd0, hsn0, g0⟩ := (hsr_spec hl_sp _ hmore).1
      have he_val : ρ e.1.val = (movePc σt q).m.regs Arch.x86.spReg + BitVec.ofNat 64 x0.reg_or_slot.val.toNat := by
        obtain ⟨hmt_ad, hnf_ad⟩ := (H.base out (nf vn npin vo)).2.2.2.2.2.2 ad 8#u8 hm_ro
        have hgv := hg_ad.2 hmt_ad E ρ φ coh
        unfold BeamcProofs.CertCheck.Coh.GoodV at hgv
        rw [ite_eq_right (by simp [hnf_ad])] at hgv
        have hspv := BeamcProofs.CertCheck.SegprodGcStubMach.spnode_evalC
          (sp := cl.sp) (xo := x0.reg_or_slot) h0x hadd0 hsn0 g0
          fa1.1 (gA.trans p01) noA fa1.2.2.2.1 coh.pv (Reads.ofState σt.m)
        rw [hgv, hspv, pinSp, BitVec.add_assoc]
      have hlt_addr : ((movePc σt q).m.regs Arch.x86.spReg).toNat + x0.reg_or_slot.val.toNat + 8 ≤
          (movePc σt q).stackTop.toNat := slotOk x0 hspn hx0 hk0 h0x
      have htop_lt : (movePc σt q).stackTop.toNat < 2 ^ 64 := BitVec.isLt _
      have htoNat : (ρ e.1.val).toNat = ((movePc σt q).m.regs Arch.x86.spReg).toNat + x0.reg_or_slot.val.toNat := by
        rw [he_val, BitVec.toNat_add, BitVec.toNat_ofNat]
        have hlt_off : x0.reg_or_slot.val.toNat < 2 ^ 64 := by omega
        rw [Nat.mod_eq_of_lt hlt_off, Nat.mod_eq_of_lt (by omega)]
      have hlo' : (movePc σt q).stackLo.toNat ≤ (ρ e.1.val).toNat := by
        change σt.stackLo.toNat ≤ (ρ e.1.val).toNat
        have hsp' : ((movePc σt q).m.regs Arch.x86.spReg).toNat = (σt.m.regs Arch.x86.spReg).toNat := rfl
        omega
      exact ⟨by omega, by rw [hz.stack]; exact ⟨by decide, hlo', htoNat ▸ hlt_addr⟩⟩

set_option maxHeartbeats 1000000 in
/-- **The site of a stack growth in a cold stub, taken**: the machine is moved to the growth's op `q` (`still`: the stub
of a growth saves and moves nothing), takes its row, and is moved to the stub's `back`. The row keeps the argument
registers, the step's roots. -/
theorem site_grow (H : GcAt X W ci pin ma σt σt' s choices y psT ps' ar ar2 st st2 cur cur2 k a cl sp rm ro ke)
    {cond : beamc_core.mach.Cond} {l : U32} (ho : cl.op = .Jcc cond l) {sb : mach_verify.segprod.Stub}
    (B : StubStep W ci y (restart ar2 st2 cur2) cl l sp rm ro ke sb) (framed : Framed W.mf sp cl.sp)
    (hn : sb.sp = opt_verify.seg.NONE) (args : cl.pB.ri.args.val.map (·.val) = Arch.x86.cArgs)
    {runtime : Runtime World} {signals : Runtime World → World → EntityId → List (Bool × FullVal) →
      Option FullVal → World → Prop} {row : MachEv.AbiRow} {tr : Trace} {u : MachEv.State World} {q q' : Nat}
    (keeps : row.regsKept = Arch.x86.growKeeps)
    (sat : MachEv.RowSat X.arch X.mabi X.prog runtime signals row (movePc σt q) tr u) (moved : σt' = movePc u q')
    (hc : row.collects = false) (hres : row.resumes = .next) (hws : row.writtenSlots (movePc σt q).m = [])
    (nb : ¬ row.TouchesBuf X.mabi (movePc σt q).m) (eC : Nat → BitVec 64)
    (hctx : ∀ i, i < 16 → row.ctxWrites (.xReg i) = false)
    (habi : ∀ i, i < 16 → i < X.mabi.xRegs ∧ X.mabi.ctxOff (.xReg i) = 0x68 + 8 * i)
    (hctxAddr : pin.ctx = σt.proc.ctxAddr)
    (nf : ∀ vn npin, Vo vn npin → NodeFacts y.1 y.2.1 vn)
    (tl_of : ∀ vn npin, Vo vn npin → ∀ (t u : U32), y.1.nodes.val[t.val]? = some (.Val u) →
      X.f.val_types.val[u.val]? = some .Term → ∀ ty x, vn t.val = some (ty, x) → ty = .Term)
    (prem : ∀ sep osep, Prem X σt' rm ar st ro ke ps' y (Reads.ofState σt.m) (sp != ssa_sym.sym.NONE)
      (zonesAfter X σt' sep osep)) :
    SiteAt X W ci eC pin ma σt σt' y psT ps' ar ar2 st st2 cur2 sp rm ro ke Vo := by
  obtain ⟨sn, sn'⟩ := seen_jcc H ho B
  have h0 : cl.sp = 0#i64 := by
    unfold Framed at framed
    rwa [if_pos (B.sp_eq.trans hn)] at framed
  obtain ⟨rr, -, split, hg⟩ := B.roots
  have hke : ke.val = [] := (split.1 hn).2
  have hroots : (alloc.vec.Vec.deref ro).val = BeamcProofs.CertCheck.SegprodGcInline.argLocs cl.pB := by
    rw [BeamcProofs.Ssa.deref_val]
    rcases hg with ⟨-, hg⟩ | ⟨h, -⟩
    · exact (BeamcProofs.CertCheck.SegprodGcInline.gc_roots_args hg h0).1
    · exact absurd hn h
  have hargs : ∀ r ∈ cl.pB.ri.args.val, r.val ∈ row.regsKept := by
    intro r hm
    have h : r.val ∈ Arch.x86.cArgs := by
      rw [← args]
      exact List.mem_map_of_mem hm
    have sub : ∀ x ∈ Arch.x86.cArgs, x ∈ Arch.x86.growKeeps := by decide
    rw [keeps]
    exact sub _ h
  have sep := H.sep
  unfold SiteAt
  rw [sn, sn']
  rw [H.x86] at sat sep ⊢
  subst moved
  have xg : row.TouchesBuf X.mabi (movePc σt q).m → MachEv.XExtraSep X.mabi X.prog (movePc σt q) :=
    fun h => absurd h nb
  obtain ⟨hfn2, hent, hspS⟩ : u.func = (movePc σt q).func ∧ u.entered = (movePc σt q).entered ∧
      u.m.regs Arch.x86.spReg = (movePc σt q).m.regs Arch.x86.spReg := by
    have h := sat
    unfold MachEv.RowSat at h
    simp only [hres] at h
    exact ⟨h.1.2.1, h.1.2.2.2.1, h.1.2.2.2.2⟩
  obtain ⟨top, lo, ca⟩ : u.stackTop = (movePc σt q).stackTop ∧ u.stackLo = (movePc σt q).stackLo ∧
      u.proc.ctxAddr = (movePc σt q).proc.ctxAddr := by
    have h := sat
    unfold MachEv.RowSat at h
    obtain ⟨-, -, top, lo, -, -, -, -, ca, -⟩ := h
    exact ⟨top, lo, ca⟩
  intro Zn vn npin vo hz
  obtain ⟨hz', zst, zct⟩ := zonesIn_collect (arch := Arch.x86) (prog := X.prog) (s' := movePc u q')
    (hz.congr rfl rfl rfl rfl rfl rfl : ZonesIn X.mabi (movePc σt q) Zn) sep H.osep sep.2.2.2.1 sep.1 lo top ca
  have zone := BeamcProofs.CertCheck.HeapZoneOf.zone_heapView sep H.osep sep.2.2.2.1 sep.1 (Nat.le_refl _)
  refine ⟨_, fun _ => none, hz', (fun _ _ h => by cases h),
    .inr (fun ad hm => by simp [hroots, BeamcProofs.CertCheck.SegprodGcInline.argLocs] at hm),
    zone, fun saved ar1 st1 ar3 st3 out tl ub =>
    ⟨⟨homeCsr Arch.x86 X.prog (movePc u q'), ?_⟩,
      fun ad hm => by simp [hroots, BeamcProofs.CertCheck.SegprodGcInline.argLocs] at hm,
      fun _ _ _ _ _ _ _ _ _ ⟨ad, hm, _⟩ => by simp [hroots, BeamcProofs.CertCheck.SegprodGcInline.argLocs] at hm,
      prem sep H.osep saved ar1 st1 ar3 st3 out⟩⟩
  obtain ⟨fa1, fa3, -, tab, tagV, sizeV, -⟩ := H.base out (nf vn npin vo)
  have hsv := out
  obtain ⟨sv, _, _, _, _, _, _, _, _, _, _, ⟨hsv, -⟩, esv, -⟩ := hsv
  subst esv
  have savedOk := savedOk_nil hke hsv
  have hm := homes_jcc H ho framed q (Zn := Zn) fa1 tab eC npin
  exact BeamcProofs.CertCheck.SegprodGcSite.gcSite_keep (pin' := npin) sat hc hres hws xg hroots hargs
    (fun E ρ φ coh hP evn cv le =>
      ⟨BeamcProofs.CertCheck.HeapZoneOf.heapZone_keep sat hc hres hws xg hroots hargs out fa3.2.2.1 fa3.2.2.2.1 fa3.1 tl
        zone tagV sizeV H.hMv E ρ φ coh hP evn cv le,
       fun b k w hw hcr hb _ => (cursor_false_of_sep coh hz H.sep0 hw hcr hb).elim⟩)
    (BeamcProofs.CertCheck.CsrSiteMach.savedKeep_of_keep sat hc hres hws xg savedOk)
    (csrSite_homeCsr (s' := movePc u q') hm hfn2 hspS (fun h => hent.trans h) (fun h => .inl (hent.symm.trans h))
      savedOk)
    (H.opens out (nf vn npin vo) ub B.slots8 (fun q x h => (zone q x h).2)
      (fun E ρ φ coh hP hpin evn cvE vle => BeamcProofs.RouteB.Checker.GcTgtRun.movedTerm_of_gcOut out H.event H.facts H.below
        H.cov H.hMv H.pendBelow (nf vn npin vo) (tl_of vn npin vo) coh hP hpin evn cvE vle
        (by
          obtain ⟨-, -, hkr, -, -, hcol⟩ := BeamcProofs.CertCheck.SegprodGcSite.rowSat_frame sat hres hws xg
          simp only [hc, Bool.false_eq_true, ↓reduceIte] at hcol
          have keep := BeamcProofs.CertCheck.SegprodGcInline.argLocs_kept hroots hargs hkr
          intro r hr x hx
          have e : (movePc u q').m.regs r.val = (movePc σt q).m.regs r.val := keep r hr
          change FullRepr _ ((movePc u q').m.regs r.val) x
          rw [e]; exact hcol.2.2.1.1 _ _ hx)
        (fun _ => none)
        (fun u0 hunc _ _ _ _ => by
          obtain ⟨ad, hm, -⟩ := hunc.2.2.2.1
          simp [hroots, BeamcProofs.CertCheck.SegprodGcInline.argLocs] at hm)
        (BeamcProofs.RouteB.Checker.GcTgtRun.moved_word_eq_of_gcOut out H.below H.cov H.hMv H.facts)
        (fun u0 _ hunc _ _ _ => by
          obtain ⟨ad, hm, -⟩ := hunc.2.2.2.1
          simp [hroots, BeamcProofs.CertCheck.SegprodGcInline.argLocs] at hm))) zst zct
    (fun _ => hctx) habi (fun E _ _ _ hP => hP.1.1.2.2.trans hctxAddr)

/-! ## The branch taken, into a collecting stub -/

/-- **The machine's run from a branch into its cold stub and back**: `st 0` is at the stub's label `l`, `st J` the first
state at its `back`; with what `StubPass.stub_pass` asks of the function and the producer's call. -/
structure Taken (X : CutCtx World) (W : SegCalls) (σt σt' : MachEv.State World) (p : mach_verify.segprod.Prod)
    (l : U32) (sb : mach_verify.segprod.Stub) (thunkOf : Nat → Option MachEv.ThunkKind)
    (unpack : BitVec 64 → Option (Nat × Nat × Nat)) (exportOf : Nat → Nat → Nat → Option (BitVec 64))
    (runtime : Runtime World) (st : Nat → MachEv.State World) (J pl : Nat) : Prop where
  ops : X.prog.funcs[X.func]? = some W.mf.ops.val
  start : st 0 = movePc σt pl
  label : W.mf.ops.val[pl]? = some (.Label l)
  steps : BeamcProofs.CertCheck.SegprodGcStubRun.Steps Arch.x86 X.mabi X.prog
    (MachEv.abiTable (W := World) Arch.x86 thunkOf unpack exportOf) runtime st J
  last : st J = σt'
  back : W.mf.ops.val[(st J).m.pc]? = some (.Label sb.back)
  first : ∀ j, 0 < j → j < J → W.mf.ops.val[(st j).m.pc]? ≠ some (.Label sb.back)
  ne : l ≠ sb.back
  /-- `StubLoop.scan_not_back`. -/
  notBack : ∀ (frame : I64) (scE : mach_verify.segprod.StubScan), W.mf.ops.val[scE.i.val]? = some (.Jmp sb.back) →
    scE.back = opt_verify.seg.NONE → ∀ pc, BeamcProofs.RouteB.Checker.StubLoop.InRest p W.mf frame scE pc →
      W.mf.ops.val[pc]? ≠ some (.Label sb.back)
  regs : mach_verify.segprod.regs_of beamc_core.mach.X86_REGS = ok p.ri
  lp : LP W.mf p.label_pos
  below : LabelsBelow W.mf
  uniq : BeamcProofs.Sim.F0.LabelsUnique W.mf.ops.val
  room : ∀ fr, BeamcProofs.CertCheck.SegprodGcStubMach.FrameIs p fr → ∀ j, j < J →
    (∃ src off, W.mf.ops.val[(st j).m.pc]? = some (.Store src p.ri.sp off)) →
      ((st j).m.regs p.ri.sp.val).toNat + fr.val ≤ 2 ^ 64 ∧
        (((st j).m.regs p.ri.sp.val).toNat + fr.val ≤ (st j).proc.youngLo.toNat ∨
          ((st j).m.regs Arch.x86.heapReg).toNat ≤ ((st j).m.regs p.ri.sp.val).toNat)
  sepAt : ∀ j, j ≤ J → MachEv.Separated Arch.x86 X.mabi (st j)

section Collect
open BeamcProofs.CertCheck.SegprodGcStubMach (FrameIs ScanAt RootsAt)
open BeamcProofs.CertCheck.SegprodGcSiteDispatch (labelsAgree_of noLabelNone_of segSound_gc_stub)
open BeamcProofs.RouteB.Checker.StubPass (Pass stub_pass)
open BeamcProofs.RouteB.Checker.StubStays (regsAre_x86)
variable {thunkOf : Nat → Option MachEv.ThunkKind} {unpack : BitVec 64 → Option (Nat × Nat × Nat)}
  {exportOf : Nat → Nat → Nat → Option (BitVec 64)} {runtime : Runtime World} {stt : Nat → MachEv.State World}
  {J pl : Nat}

/-- **The machine's pass through the stub, for the scan the producer read.** -/
theorem Taken.pass {p : mach_verify.segprod.Prod} {l : U32} {sb : mach_verify.segprod.Stub}
    (T : Taken X W σt σt' p l sb thunkOf unpack exportOf runtime stt J pl) (hf : σt.func = X.func)
    (hst : mach_verify.segprod.stub_at p W.mf l = ok (some sb)) {frame : I64} {i0 : Usize}
    {scE : mach_verify.segprod.StubScan} (hat : ScanAt p l i0)
    (hrun : Relation.ReflTransGen (ScanStep p W.mf frame) (scan0 i0) scE)
    (hE : W.mf.ops.val[scE.i.val]? = some (.Jmp sb.back)) (hbE : scE.back = opt_verify.seg.NONE)
    (hcE : scE.called = true) :
    ∃ K a b cop mF, Pass Arch.x86 X.mabi X.prog (MachEv.abiTable (W := World) Arch.x86 thunkOf unpack exportOf) runtime
      p W.mf frame i0 scE sb.back stt J K a b cop mF := by
  obtain ⟨pos0, hpos, hnp, hi0⟩ := hat
  have R := regsAre_x86 T.regs
  exact (stub_pass (labelsAgree_of T.lp T.below T.uniq) (noLabelNone_of T.below) R.heap R.args hst T.ne hpos hnp hi0
    hrun hcE hE hbE (T.notBack frame scE hE hbE) T.ops (by rw [T.start]; exact hf)
    (by rw [T.start]; exact T.label) T.room T.steps T.back T.first).2

set_option maxHeartbeats 2000000 in
/-- **The site of a collecting cold stub, taken** (`segSound_gc_stub` at the machine's pass). The callers' activations
lie above this frame (`chain`), which is in the process stack (`low`); `frameLe`: the frame the producer scans with is
the function's. -/
theorem site_collect (H : GcAt X W ci pin ma σt σt' s choices y psT ps' ar ar2 st st2 cur cur2 k a cl sp rm ro ke)
    {cond : beamc_core.mach.Cond} {l : U32} (ho : cl.op = .Jcc cond l) {sb : mach_verify.segprod.Stub}
    (B : StubStep W ci y (restart ar2 st2 cur2) cl l sp rm ro ke sb) (framed : Framed W.mf sp cl.sp)
    (collect : sb.collects = true) (T : Taken X W σt σt' cl.pB l sb thunkOf unpack exportOf runtime stt J pl)
    (mfIn : BeamcProofs.Sim.F0.CertBridge.MfIn Arch.x86.csrs X.prog X.func W.mf)
    (hff : mach_verify.segprod.frame_fits W.mf = ok true)
    (frameLe : ∀ fr, FrameIs cl.pB fr → fr.val ≤ W.mf.frame_size.val)
    (fc : BeamcProofs.RouteB.Checker.Callee.FrameCert Arch.x86 X.prog)
    (chain : BeamcProofs.RouteB.Checker.Callee.ChainUp Arch.x86 X.prog σt)
    (low : σt.stackLo.toNat ≤ (σt.m.regs Arch.x86.spReg).toNat) (eC : Nat → BitVec 64)
    (nf : ∀ vn npin, Vo vn npin → NodeFacts y.1 y.2.1 vn)
    (tl_of : ∀ vn npin, Vo vn npin → ∀ (t u : U32), y.1.nodes.val[t.val]? = some (.Val u) →
      X.f.val_types.val[u.val]? = some .Term → ∀ ty x, vn t.val = some (ty, x) → ty = .Term)
    (prem : ∀ sep osep, Prem X σt' rm ar st ro ke ps' y (Reads.ofState σt.m) (sp != ssa_sym.sym.NONE)
      (zonesAfter X σt' sep osep)) :
    SiteAt X W ci eC pin ma σt σt' y psT ps' ar ar2 st st2 cur2 sp rm ro ke Vo := by
  obtain ⟨sn, sn'⟩ := seen_jcc H ho B
  obtain ⟨hfn, hsp, hen, -⟩ := sp_jcc H ho
  obtain ⟨o, hr⟩ := B.step_ok
  have hoff : BeamcProofs.CertCheck.SegprodGcSiteDispatch.OffOK W.mf cl.sp := by
    rcases hen with h | ⟨h, -⟩
    · exact Or.inl h
    · exact Or.inr h
  obtain ⟨roots, kept, room, sg, frame, i0, scE, hsg, hkind, uniq, -, nn, -, hat, hfis, hrun, hjmp, hbE, hcE, hspE,
    site⟩ := segSound_gc_stub (W := World) cl hr ho B.stub collect hff hoff T.regs T.lp T.below T.uniq
  -- the step the walk is at is that one
  obtain ⟨jb, bb, lo, hbb, hbk⟩ := B.pushed
  have ej := uniq jb bb lo hbb ⟨_, _, _, _, hbk⟩
  rw [ej, hsg] at hbb
  cases hbb
  rw [hkind] at hbk
  injection hbk with _ e2 e3 _
  subst e2
  subst e3
  obtain ⟨K, sa, b, cop, mF, Ps⟩ := T.pass hfn B.stub hat hrun hjmp hbE hcE
  have R := regsAre_x86 T.regs
  -- the state at the call: the branch's, but for the machine
  have eK : stt K = { movePc σt pl with m := (stt K).m } := by
    have h := Ps.before
    rwa [T.start] at h
  have funcK : (stt K).func = σt.func := (congrArg MachEv.State.func eK).trans rfl
  have framesK : (stt K).frames = σt.frames := (congrArg MachEv.State.frames eK).trans rfl
  have topK : (stt K).stackTop = σt.stackTop := (congrArg MachEv.State.stackTop eK).trans rfl
  have loK : (stt K).stackLo = σt.stackLo := (congrArg MachEv.State.stackLo eK).trans rfl
  have procK : (stt K).proc = σt.proc := (congrArg MachEv.State.proc eK).trans rfl
  have spK : (stt K).m.regs Arch.x86.spReg = σt.m.regs Arch.x86.spReg := by
    rw [Ps.regs Arch.x86.spReg fun d hd e => (R.args d hd).1 (e.trans R.sp.symm), T.start]
    rfl
  have chainK : BeamcProofs.RouteB.Checker.Callee.ChainUp Arch.x86 X.prog (stt K) := by
    unfold BeamcProofs.RouteB.Checker.Callee.ChainUp at chain ⊢
    rw [spK, funcK, framesK, topK]
    exact chain
  -- its call
  obtain ⟨sym, hop, hsym⟩ : ∃ sym, W.mf.ops.val[(stt K).m.pc]? = some (.CallRt sym sb.sp) ∧
      (sym = .Yield ∨ sym = .GcAlloc) := by
    have h := Ps.split.op
    rw [← Ps.atCall] at h
    rcases Ps.split.callAt with ⟨sym, e, hs, -⟩ | ⟨-, e⟩
    · rw [e, hspE] at h
      exact ⟨sym, h, hs⟩
    · exact absurd (hspE.symm.trans e) nn
  have hcal : (MachEv.abiTable (W := World) Arch.x86 thunkOf unpack exportOf).calleeAt X.prog (stt K).func
      (stt K).m.pc = some (.rt sym) := by
    have h : X.prog.opAt (stt K).func (stt K).m.pc = some (.CallRt sym sb.sp) := by
      rw [funcK, hfn]
      simp [MachEv.Prog.opAt, T.ops, hop]
    simp [MachEv.AbiTable.calleeAt, h]
  obtain ⟨tr, e⟩ := Ps.step
  have sat := (BeamcProofs.Sim.F0.step_call' hcal e).2
  have hc : ((MachEv.abiTable (W := World) Arch.x86 thunkOf unpack exportOf).row (.rt sym)).collects = true := by
    rcases hsym with rfl | rfl <;> rfl
  have hres : ((MachEv.abiTable (W := World) Arch.x86 thunkOf unpack exportOf).row (.rt sym)).resumes = .next := by
    rcases hsym with rfl | rfl <;> rfl
  have hws : ((MachEv.abiTable (W := World) Arch.x86 thunkOf unpack exportOf).row (.rt sym)).writtenSlots
      (stt K).m = [] := by
    rcases hsym with rfl | rfl <;> rfl
  have xg : ((MachEv.abiTable (W := World) Arch.x86 thunkOf unpack exportOf).row (.rt sym)).TouchesBuf X.mabi
      (stt K).m → MachEv.XExtraSep X.mabi X.prog (stt K) := by
    intro h
    have hb := fun j => MachEv.abiTable_noBuffer_except (W := World) Arch.x86 thunkOf unpack exportOf (.rt sym)
      (stt K).m j (by rcases hsym with rfl | rfl <;> nofun) nofun (by rcases hsym with rfl | rfl <;> nofun)
    exact absurd h (MachEv.AbiRow.not_touchesBuf (fun j => (hb j).1) (by rw [(hb 0).2]; exact Nat.zero_le _))
  obtain ⟨top, slo, ca⟩ : (stt (K + 1)).stackTop = (stt K).stackTop ∧ (stt (K + 1)).stackLo = (stt K).stackLo ∧
      (stt (K + 1)).proc.ctxAddr = (stt K).proc.ctxAddr := by
    have h := sat
    unfold MachEv.RowSat at h
    obtain ⟨-, -, top, lo, -, -, -, -, ca, -⟩ := h
    exact ⟨top, lo, ca⟩
  -- the states at the step's ends
  obtain ⟨kb, -, eJ⟩ := Ps.after
  rw [T.last] at eJ
  have r0 : Reads.ofState (stt 1).m = Reads.ofState σt.m := by
    rw [Ps.first.1, T.start]
    rfl
  have r1 : Reads.ofState mF = Reads.ofState σt'.m := by
    rw [eJ]
    rfl
  have w0 : MachEv.heapView Arch.x86 X.prog (stt K) = MachEv.heapView Arch.x86 X.prog σt := by
    rw [Ps.viewPre, T.start]
    rfl
  have w1 : MachEv.heapView Arch.x86 X.prog (stt (K + 1)) = MachEv.heapView Arch.x86 X.prog σt' := by
    rw [← T.last]
    exact Ps.viewPost.symm
  have h1 : homeCsr Arch.x86 X.prog { stt (K + 1) with m := mF } = homeCsr Arch.x86 X.prog σt' := by
    rw [eJ]
    rfl
  have m0 : ({ stt K with m := (stt 1).m } : MachEv.State World) = movePc σt (pl + 1) := by
    rw [eK, Ps.first.1, T.start]
    rfl
  have noNone' : opt_verify.seg.Loc.Reg opt_verify.seg.NONE ∉ roots.val := H.noNone
  obtain ⟨gA, noA⟩ := H.grows
  have sep := H.sep
  unfold SiteAt
  rw [sn, sn']
  rw [H.x86] at sep ⊢
  intro Zn vn npin vo hz
  obtain ⟨hz', zst, zct⟩ := zonesIn_collect (arch := Arch.x86) (prog := X.prog) hz sep H.osep sep.2.2.2.1 sep.1
    (by rw [eJ]; exact slo.trans loK) (by rw [eJ]; exact top.trans topK)
    (by rw [eJ]; exact ca.trans (congrArg _ procK))
  have zone := BeamcProofs.CertCheck.HeapZoneOf.zone_heapView sep H.osep sep.2.2.2.1 sep.1 (Nat.le_refl _)
  let mv : Nat → Option (BitVec 64) :=
    BeamcProofs.RouteB.Checker.GcTgtRun.gcSlotMv pin.sp (Reads.ofState σt'.m) ar st
  refine ⟨_, mv, hz', fun x w hmv => ?_, .inl rfl, zone, fun saved ar1 st1 ar3 st3 out tl ub =>
    ⟨⟨homeCsr Arch.x86 X.prog σt', ?_⟩,
      fun ad hm => (H.base out (nf vn npin vo)).2.2.2.2.2.2 ad 8#u8 hm,
      ?_,
      prem sep H.osep saved ar1 st1 ar3 st3 out⟩⟩
  · obtain ⟨e1, e2, -⟩ := BeamcProofs.CertCheck.CutWalk.gc_event_same (Reads.ofState σt'.m) H.event
    have g := BeamcProofs.RouteB.Checker.GcTgtRun.gcSlotMv_forced H.facts.1 hmv
    exact ⟨by rw [e2]; exact g.1, fun E ρ φ hc hsp => g.2 E ρ φ (by rw [← e1, ← e2]; exact hc) hsp⟩
  rw [← r0] at out
  obtain ⟨fa1, fa3, srt, tab, tagV, sizeV, tree⟩ := H.base out (nf vn npin vo)
  obtain ⟨p01, -⟩ := gcOut_mid out
  have hsv := out
  obtain ⟨sv, _, _, _, _, _, _, _, _, _, _, ⟨hsv, -⟩, esv, -⟩ := hsv
  subst esv
  have mfK : BeamcProofs.Sim.F0.CertBridge.MfIn Arch.x86.csrs X.prog (stt K).func W.mf := by
    rw [funcK, hfn]
    exact mfIn
  have hm : HomesAt Arch.x86 X.prog { stt K with m := (stt 1).m } (sp != ssa_sym.sym.NONE) Zn ar1 st1
      (CutEnvV X eC pin ma Zn npin y psT) := by
    rw [m0]
    exact homes_jcc H ho framed (pl + 1) fa1 tab eC npin
  have callers : ∀ x ∈ BeamcProofs.CertCheck.SegprodGcStubMach.callerRoots Arch.x86 X.prog (stt K), ∀ q,
      x = MachEv.Loc.slot q → (q.toNat : Int) + 8 ≤ ((stt K).m.regs Arch.x86.spReg).toNat ∨
        (((stt K).m.regs Arch.x86.spReg).toNat : Int) + ((W.mf.frame_size.val : Int) -
          8 * (MachEv.savedCsrs [3, 5, 12] W.mf.saved_csr_mask.val).length) ≤ q.toNat := by
    intro x hx q hq
    have h := callerRoots_above BeamcProofs.RouteB.Checker.Callee.saveLayout_x86 fc chainK x hx q hq
    have hb : BeamcProofs.Sim.F0.saveBytes Arch.x86 X.prog (stt K).func =
        8 * (MachEv.savedCsrs [3, 5, 12] W.mf.saved_csr_mask.val).length := by
      unfold BeamcProofs.Sim.F0.saveBytes MachEv.Prog.saved
      rw [mfK.mask]
      rfl
    rw [hb, mfK.frame] at h
    right
    omega
  have frameIn : (((stt K).m.regs Arch.x86.spReg).toNat : Int) + frame.val ≤ (stt K).stackTop.toNat := by
    have h := BeamcProofs.RouteB.Checker.Callee.chain_le chainK.2
    have h' := frameLe frame hfis
    rw [mfK.frame] at h
    omega
  have key := (site sat hc hres hws xg Ps.first.2 Ps.pre Ps.split.call Ps.split.after Ps.post Ps.resumed mfK hop
    frameIn chainK.1 callers (T.sepAt K (by have := Ps.lt; omega)) (by rw [loK, spK]; exact low) noNone' hsv fa1.1
    (gA.trans p01) noA
    (fun E _ _ _ hP => by
      have e : E.spEntry = pin.sp := hP.1.1.2.1
      rw [spK, e]
      exact hsp)
    (fun ra E ρ φ coh hP evn cv le g gImm gRoots =>
      ⟨BeamcProofs.CertCheck.HeapZoneOf.heapZone_collect sat hc hres hws xg out B.slots8 tree fa3.2.2.1
        fa3.2.2.2.1 fa3.1 tl ra.1 ra.2 (fun a x h => zone a x (by rw [← w1]; exact h)) tagV sizeV
        (by rw [none_eq, B.sp_eq]; exact bne_iff_ne.mpr (B.row collect).1) H.hMv E ρ φ coh hP evn cv le g gImm gRoots,
       fun b k w hw hcr hb _ => (cursor_false_of_sep coh hz H.sep0 hw hcr hb).elim⟩)
    hm
    (BeamcProofs.CertCheck.CsrHomesOk.csrHomesHeld_applyGc (applyGc_at H.iter H.step.at_ H.kind).1 out srt)
    (PE' := CutEnvV X (homeCsr Arch.x86 X.prog σt') pin ma _
      (gcPinH ps' npin st2 (Reads.ofState σt'.m) mv)
      (ar2, st2, cur2, certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true) ps')
    (by
      intro ra E ρ φ coh hP hpin evn cvE vle
      rw [w1, h1]
      exact H.opens out (nf vn npin vo) ub B.slots8 (fun q x h => (zone q x h).2)
        (fun E ρ φ coh hP hpin evn cvE vle => BeamcProofs.RouteB.Checker.GcTgtRun.movedTerm_of_gcOut out H.event H.facts H.below
          H.cov H.hMv H.pendBelow (nf vn npin vo) (tl_of vn npin vo) coh hP hpin evn cvE vle
          (fun r hr x hx => by
            obtain ⟨-, -, -, -, -, hcol⟩ := BeamcProofs.CertCheck.SegprodGcSite.rowSat_frame sat hres hws xg
            simp only [hc, ↓reduceIte] at hcol
            obtain ⟨l, hl, he0, he1⟩ := ra.1 r hr
            rw [he0] at hx
            rw [← r1, he1]
            exact (hcol.1.1 l hl x (by rw [w0]; exact hx) |> fun h => by rwa [w1] at h))
          mv
          (fun u hunc t x hm_in hge hrep => by
            obtain ⟨-, -, -, -, -, hcol⟩ := BeamcProofs.CertCheck.SegprodGcSite.rowSat_frame sat hres hws xg
            simp only [hc, ↓reduceIte] at hcol
            obtain ⟨ad, hm_ro, hg_ad⟩ := hunc.2.2.2.1
            obtain ⟨l, hl, he0, he1⟩ := ra.2 E ρ φ coh hP ad 8#u8 hm_ro
            have heq_ad : BeamcProofs.CertCheck.EvalStable.evalC (MachInv.wArena ar1) E ρ
                (Reads.ofState (stt 1).m) ad.val = ρ u.1.val := by
              obtain ⟨hmt_ad, hnf_ad⟩ := tree ad 8#u8 hm_ro
              have hgv := hg_ad.2 hmt_ad E ρ φ coh
              unfold BeamcProofs.CertCheck.Coh.GoodV at hgv
              rw [ite_eq_right (by simp [hnf_ad])] at hgv
              exact hgv.symm
            have hr_s : FullRepr (MachEv.heapView Arch.x86 X.prog σt')
                ((Reads.ofState σt'.m).mem.read64 (ρ u.1.val)) x := by
              rw [← r1, ← heq_ad, he1]
              exact (hcol.1.1 l hl x (by rw [w0, ← he0, heq_ad]; exact hrep) |> fun h => by rwa [w1] at h)
            exact ⟨BeamcProofs.RouteB.Checker.GcTgtRun.gcSlotMv_eq_of_gcOut out H.facts coh hP.1.1.2.1 u t hunc hm_in hge,
              hr_s⟩)
          (BeamcProofs.RouteB.Checker.GcTgtRun.moved_word_eq_of_gcOut out H.below H.cov H.hMv H.facts)
          (BeamcProofs.RouteB.Checker.GcTgtRun.slot_fresh_of_gcOut out H.below H.cov H.facts)) E ρ φ coh hP hpin evn cvE (by rw [← w0]; exact vle))
    zst zct (by rw [none_eq, B.sp_eq]; exact bne_iff_ne.mpr (B.row collect).1)).1
  rw [r0, r1, w0, w1, h1] at key
  exact key
  · intro E ρ φ coh hP _ e _ he8 ⟨ad, hm_ro, hg_ad⟩
    obtain ⟨fa1, -⟩ := H.base out (nf vn npin vo)
    obtain ⟨p01, -⟩ := gcOut_mid out
    have pinSp : σt.m.regs Arch.x86.spReg = E.spEntry + cl.sp.bv := by
      have e' : E.spEntry = pin.sp := hP.1.1.2.1
      rw [e']; exact hsp
    have hspn : sb.sp ≠ opt_verify.seg.NONE := (B.row collect).1
    have hl_sp : sb.sp.val < W.mf.safepoints.val.length := (B.row collect).2
    obtain ⟨rr, -, split, hg⟩ := B.roots
    rcases hg with ⟨h0, -⟩ | ⟨-, more, hmr, hsub, -, -⟩
    · exact absurd h0 hspn
    have hmore : opt_verify.seg.Loc.Mem ad 8#u8 ∈ more.val := by
      rw [BeamcProofs.Ssa.deref_val] at hm_ro
      rcases hsub _ hm_ro with hrr | hmo
      · obtain ⟨_, _, _, e_reg, _⟩ := split.2.1 _ hrr; cases e_reg
      · exact hmo
    obtain ⟨-, hsr_spec⟩ := BeamcProofs.CertCheck.SegprodGcStub.stub_row_roots_spec hmr
    obtain ⟨-, x0, hx0, hk0, h0x, off0, ar0', ar0'', hadd0, hsn0, g0⟩ := (hsr_spec hl_sp _ hmore).1
    have he_val : ρ e.1.val = σt.m.regs Arch.x86.spReg + BitVec.ofNat 64 x0.reg_or_slot.val.toNat := by
      obtain ⟨hmt_ad, hnf_ad⟩ := (H.base out (nf vn npin vo)).2.2.2.2.2.2 ad 8#u8 hm_ro
      have hgv := hg_ad.2 hmt_ad E ρ φ coh
      unfold BeamcProofs.CertCheck.Coh.GoodV at hgv
      rw [ite_eq_right (by simp [hnf_ad])] at hgv
      have hspv := BeamcProofs.CertCheck.SegprodGcStubMach.spnode_evalC
        (sp := cl.sp) (xo := x0.reg_or_slot) h0x hadd0 hsn0 g0
        fa1.1 (gA.trans p01) noA fa1.2.2.2.1 coh.pv (Reads.ofState σt.m)
      rw [hgv, hspv, pinSp, BitVec.add_assoc]
    have hlt_addr : (σt.m.regs Arch.x86.spReg).toNat + x0.reg_or_slot.val.toNat + 8 ≤
        σt.stackTop.toNat := by
      have mfK : BeamcProofs.Sim.F0.CertBridge.MfIn Arch.x86.csrs X.prog (stt K).func W.mf := by
        rw [funcK, hfn]
        exact mfIn
      have hrow_eq := BeamcProofs.CertCheck.SegprodGcInline.stackRoots_callRt mfK hop (B.row collect).1 (B.row collect).2
      have hmem_sr : BeamcProofs.Sim.MachEv.FLoc.slot x0.reg_or_slot.val.toNat ∈
          (W.mf.safepoints.val[sb.sp.val]).roots.val.filterMap (BeamcProofs.Sim.F0.CertBridge.rootAbs Arch.x86.csrs) := by
        rw [List.mem_filterMap]
        exact ⟨x0, hx0, by simp [BeamcProofs.Sim.F0.CertBridge.rootAbs, BeamcProofs.Sim.F0.CertBridge.rootRaw, ite_eq_left h0x, hk0]⟩
      have hle := fc.slots (stt K).func ((stt K).m.pc + 1) _ hrow_eq _ hmem_sr _ rfl
      have hfr_sz : X.prog.frameSize (stt K).func = W.mf.frame_size.val := mfK.frame
      have hfits_k : ((stt K).m.regs Arch.x86.spReg).toNat + X.prog.frameSize (stt K).func ≤
          (stt K).stackTop.toNat := by
        have h := BeamcProofs.RouteB.Checker.Callee.chain_le chainK.2
        omega
      rw [spK, topK] at hfits_k
      omega
    have htop_lt : σt.stackTop.toNat < 2 ^ 64 := BitVec.isLt _
    have htoNat : (ρ e.1.val).toNat = (σt.m.regs Arch.x86.spReg).toNat + x0.reg_or_slot.val.toNat := by
      rw [he_val, BitVec.toNat_add, BitVec.toNat_ofNat]
      have hlt_off : x0.reg_or_slot.val.toNat < 2 ^ 64 := by omega
      rw [Nat.mod_eq_of_lt hlt_off, Nat.mod_eq_of_lt (by omega)]
    exact ⟨by omega, by rw [hz.stack]; exact ⟨by decide, Nat.le_trans low (by omega), htoNat ▸ hlt_addr⟩⟩

end Collect

end Site

end BeamcProofs.RouteB.Checker.GcStubSite
