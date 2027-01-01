import BeamcProofs.CertCheck.HeapRegFrom
import BeamcProofs.CertCheck.MovedWords
import BeamcProofs.CertCheck.CutInv

/-!
# An epoch's own valuation, as the look for moved values asks it (MOVED-OK; G7)

Where the target walk stands in epoch `e` its coherence has a valuation, which `coh_extend_val` carries to the src
walk's arena. `epochAt_of` reads the extended one as `EpochAt`: its view is the machine's where it reads the epoch's
memory (`trim`), and the epoch's allocations are what the machine's view reads (`RegionOK`, from the zones and the heap
register, as `end_val` does for `alloc_word`). `RecOf` is what the src walk's record must say of the epoch.
-/

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.CertCheck.MovedWords

open BeamcCore.CertCheck
open BeamcProofs.Sim (HeapView Memory)
open BeamcProofs.SsaSym (Env)
open BeamcProofs.SsaSym.W
open BeamcProofs.CertCheck.YoungBelowHeap0
open BeamcProofs.RouteB.Checker.MachInv (wArena PathVal applyWrites RegHolds FlagState)
open BeamcProofs.RouteB.Cut.Word (ValSem EnvSide EnvSpan AliveLive LitFlag)
open BeamcProofs.RouteB.Cut.Wexpand (SrcFreshNone)
open BeamcProofs.CertCheck.CutWalk (EndFacts)

/-- **The heap words a record keeps of the epoch of `st`**: the state's writes, and its allocation words or none. -/
def HeapRec (st : certcheck_mach.MState) (mem : List (U32 × U8 × U32)) (heap heap0 : U32) (room : I64) : Prop :=
  mem = st.mem.val ∧ (heap0 = ssa_sym.sym.NONE ∨ (heap0 = st.heap0 ∧ room = st.room ∧
    st.heap_reg ≠ ssa_sym.sym.NONE ∧
    (heap = ssa_sym.sym.NONE ∨ ∀ h, RegHolds st st.heap_reg.val h → h = heap.val)))

/-- **What the src walk's record `q` says of the epoch of `st`**, whose own record is `psT`. -/
structure RecOf (psT : P) (st : certcheck_mach.MState) (q : P) : Prop where
  lits : ∀ ls, certcheck_mach.path_check.lits_at q st.epoch = ok ls → ls.v.val = psT.lits.v.val
  alive : ∀ alv, certcheck_mach.path_check.alive_at q st.epoch = ok alv →
    certcheck_mach.path_check.alive_at psT st.epoch = ok alv
  now : st.epoch = q.epoch → HeapRec st q.mem.val q.heap q.heap0 q.room
  past : st.epoch ≠ q.epoch → ∀ p ∈ q.past.val, p.epoch = st.epoch → HeapRec st p.mem.val p.heap p.heap0 p.room
  gcs : ∀ g ∈ psT.gc_epochs.val, g ∈ q.gc_epochs.val
  slo : q.stack_lo = st.stack_lo
  shi : q.stack_hi = st.stack_hi

/-- **What the machine owes at the heap register**: its word is aligned, and the machine's view reads its memory from
`yl` (where the epoch's allocations begin) up to it. -/
structure HeapTop (RT : Reads) (hv : HeapView) (Zn : BeamcProofs.CertCheck.Region.Zones) (yl : Nat) (ar : Arena)
    (st : certcheck_mach.MState) : Prop where
  from_ : HeapRegFrom ar st
  above : AllocAbove Zn yl st
  al8 : st.heap_reg ≠ ssa_sym.sym.NONE → (RT.reg st.heap_reg.val).toNat % 8 = 0
  stab : st.heap_reg ≠ ssa_sym.sym.NONE → ∀ a, yl ≤ a → a + 8 ≤ (RT.reg st.heap_reg.val).toNat →
    hv.stable a = Memory.words RT.mem a

section
variable {Zn : BeamcProofs.CertCheck.Region.Zones} {RT : Reads} {hv : HeapView} {ar a : Arena}
  {st : certcheck_mach.MState} {E : WEnv} {ρ ρ' : Nat → BitVec 64} {φ : Nat → FlagState} {yl : Nat}

/-- **The epoch's allocations are what the machine's view reads.** -/
theorem regionOK_of {E' : WEnv} (hc : BeamcProofs.CertCheck.Coh.Coh Zn RT ar st E ρ φ)
    (srt : BeamcProofs.CertCheck.SubstState.Below (ar, st)) (bm : BeamcProofs.CertCheck.SegStep.BelowM (ar, st))
    (rb : BeamcProofs.CertCheck.Region.RegionBelow st ar.nodes.val.length)
    (pre : ar.nodes.val <+: a.nodes.val) (wf : BeamcProofs.SsaSym.W.Arena.WF (wArena a))
    (pv : PathVal (wArena a) E' ρ') (small : a.nodes.val.length ≤ 4294967295)
    (spE : E'.spEntry = E.spEntry) (ctxE : E'.ctx = E.ctx)
    (old : ∀ x, x < ar.nodes.val.length → ρ' x = ρ x) {M : Memory} (hM : E.memAt st.epoch.val = some M)
    (H : HeapTop RT hv Zn yl ar st) {mem : List (U32 × U8 × U32)} {heap heap0 : U32} {room : I64}
    (r : HeapRec st mem heap heap0 room) : RegionOK a ρ' hv M mem heap heap0 room st.stack_lo st.stack_hi := by
  intro n1 n0 rpos
  obtain ⟨rfl, r⟩ := r
  obtain ⟨rfl, rfl, hn, r⟩ := r.resolve_left n0
  have hall := r.resolve_left n1
  have rpos' : st.room > 0#i64 := by
    show (0#i64 : I64).val < st.room.val
    exact rpos
  obtain ⟨⟨h, hold⟩, hfrom⟩ := H.from_.2.2 n0 rpos' hn
  obtain rfl := hall h hold
  have low := youngBelow_of_region hc.region H.above n0 rpos'
  have mid := heap0_le_of_heapRegFrom hc.pv hc.region H.above H.from_ n0 rpos' hn hold
  have m8 := heap0_mod8_of_heapRegFrom hc.pv H.from_ n0 rpos' hn hold
  have ehp : ρ' heap.val = ρ heap.val := old _ (srt.2.1 _ _ hold)
  have eh0 : ρ' st.heap0.val = ρ st.heap0.val := old _ (rb.1 rpos')
  have hreg : RT.reg st.heap_reg.val = ρ heap.val := hc.hm.regs _ _ hold
  obtain ⟨M', hM', hMr⟩ := hc.hm.mem
  obtain rfl : M = M' := Option.some.inj (hM.symm.trans hM')
  have memw : applyWrites ρ' M st.mem.val = applyWrites ρ M st.mem.val :=
    BeamcProofs.CertCheck.SegStep.applyWrites_congr _ M fun e he => ⟨old _ (bm e he).1, old _ (bm e he).2⟩
  refine ⟨hc.mem8, ?_, by rw [ehp, eh0]; exact mid, by rw [eh0, ← m8, ← hreg]; exact H.al8 hn,
    fun x h1 h2 => ?_, fun arX x b hx preX ⟨off0, hbo⟩ hbc x' hx1 hx2 => ?_,
    fun x w hca rel hr hrel hle' => by
      obtain ⟨o2, z2⟩ := hc.region.alloc st.heap0 rel 8#u8 (by decide) ⟨rfl, hr, hrel, hle'⟩
      rcases hca with hca | hsa
      · obtain ⟨hw8, ba, ka, hbo, hn_ctx, hctx_off⟩ :=
          BeamcProofs.RouteB.Checker.AllocAt.alloc_apart_ctx_sound hca
        subst hw8
        have hpa := BeamcProofs.CertCheck.MemReadSem.base_off_sound
          (BeamcProofs.RouteB.Checker.AllocAt.addrVal_of_sumVal
            (BeamcProofs.CertCheck.PathValBridge.SumVal.ofPathVal pv small) (List.prefix_refl _)) hbo
        have hba : ρ' ba.val = E'.ctx :=
          pv.ctx ba (BeamcProofs.CertCheck.PathValBridge.w_of (BeamcProofs.CertCheck.MemReadSem.get_ok hn_ctx))
        have ha_eq : ρ' x.val = E.ctx + ka.bv := by rw [hpa, hba, ctxE]
        obtain ⟨o1, z1⟩ := hc.region.ctx ka hctx_off
        rw [ha_eq, eh0]
        exact BeamcProofs.CertCheck.Region.byteApart_of_disjoint o1 o2 (Zn.ctx_alloc _ _ _ _ z1 z2)
      · obtain ⟨hw8, ba, ka, hbo, hn_sp, guard, lo, nl, hguard, hlo, hnl, _, hge, _, hendh⟩ :=
          BeamcProofs.RouteB.Checker.AllocAt.alloc_apart_stack_sound hsa
        subst hw8
        have hpa := BeamcProofs.CertCheck.MemReadSem.base_off_sound
          (BeamcProofs.RouteB.Checker.AllocAt.addrVal_of_sumVal
            (BeamcProofs.CertCheck.PathValBridge.SumVal.ofPathVal pv small) (List.prefix_refl _)) hbo
        have hba : ρ' ba.val = E'.spEntry :=
          pv.spEntry ba (BeamcProofs.CertCheck.PathValBridge.w_of (BeamcProofs.CertCheck.MemReadSem.get_ok hn_sp))
        have ha_eq : ρ' x.val = E.spEntry + ka.bv := by rw [hpa, hba, spE]
        have hsw : BeamcProofs.CertCheck.Region.StackWord ka 8#u8 st :=
          ⟨guard, nl, by simpa only [lift, bind_ok] using hguard, by rw [← hlo]; exact hnl, hge, hendh⟩
        obtain ⟨o1, z1⟩ := hc.region.stack ka 8#u8 (by decide) hsw
        rw [ha_eq, eh0]
        exact BeamcProofs.CertCheck.Region.byteApart_of_disjoint o1 o2 (Zn.stack_alloc _ _ _ _ z1 z2)⟩
  · have := (room_le_of_heapRegFrom H.from_).2
    omega
  · rw [eh0] at h1
    rw [ehp, ← hreg] at h2
    rw [H.stab hn x (le_trans low h1) h2, hMr, memw]
  · have hxb := bm x hx
    have hboA : certcheck_mach.base_off a x.1 = ok (b, off0) :=
      BeamcProofs.CertCheck.Coh.base_off_prefix' preX hbo
    have hbcA : a.nodes.val[b.val]? = some .SpEntry ∨ a.nodes.val[b.val]? = some .Ctx :=
      hbc.imp (BeamcProofs.CertCheck.AddSound.prefix_getElem? preX)
              (BeamcProofs.CertCheck.AddSound.prefix_getElem? preX)
    have hscA : BeamcProofs.CertCheck.Coh.MemSpCtx Zn a ρ' st.mem.val :=
      hc.memSpCtx.extend pre wf (fun y hy => (bm y hy).1) old
    obtain ⟨hadd, hsc⟩ := hscA x b off0 hx hboA hbcA
    rw [eh0] at hx1
    rw [ehp] at hx2
    have hroom_b := room_le_of_heapRegFrom H.from_
    have hle_room : (ρ heap.val).toNat ≤ (ρ st.heap0.val).toNat + st.room.val.toNat := by
      rcases hfrom heap hold with rfl | ⟨k0, hk0, k0_0, k0_1, -⟩
      · exact Nat.le_add_right _ _
      · have val := BeamcProofs.CertCheck.MemLeaf.addrVal_of_pathVal (List.prefix_refl _) hc.pv
        have hxw : ρ heap.val = ρ st.heap0.val + k0.bv :=
          BeamcProofs.CertCheck.MemReadSem.base_off_sound (ρ := fun u => ρ u.val) val hk0
        rw [hxw, BitVec.toNat_add, BeamcProofs.CertCheck.HeapBump.i64_bv_toNat k0_0]
        have := Nat.mod_le ((ρ st.heap0.val).toNat + k0.val.toNat) (2 ^ 64)
        omega
    have hdiff_nat : x' - (ρ st.heap0.val).toNat + 8 ≤ st.room.val.toNat := by omega
    have hdiff_i64 : x' - (ρ st.heap0.val).toNat < 2 ^ 63 := by omega
    let kk : I64 := ⟨BitVec.ofNat 64 (x' - (ρ st.heap0.val).toNat)⟩
    have hkk_val : kk.val = ↑(x' - (ρ st.heap0.val).toNat) := by
      show (BitVec.ofNat 64 (x' - (ρ st.heap0.val).toNat)).toInt = _
      rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
        if_pos (by omega)]
    have hkk_nonneg : 0 ≤ kk.val := by rw [hkk_val]; omega
    have hsat : core.num.I64.saturating_add kk (UScalar.hcast .I64 8#u8) <= st.room := by
      show (core.num.I64.saturating_add kk (UScalar.hcast .I64 8#u8)).val ≤ st.room.val
      rw [BeamcProofs.CertCheck.GcOpening.sat_val,
        BeamcProofs.CertCheck.GcOpening.hcast_val _ (by simp), hkk_val]
      simp; omega
    have hhw : BeamcProofs.CertCheck.Region.HeapWord st.heap0 kk 8#u8 st :=
      ⟨rfl, rpos', by show (0#i64 : Std.I64).val ≤ kk.val; rw [hkk_val]; simp, hsat⟩
    have hal := hc.region.alloc st.heap0 kk 8#u8 (by decide) hhw
    have haddr : (ρ st.heap0.val + kk.bv).toNat = x' := by
      rw [BitVec.toNat_add, BeamcProofs.CertCheck.HeapBump.i64_bv_toNat hkk_nonneg, hkk_val]
      have hx'lt : x' < 2 ^ 64 := by have := (ρ heap.val).isLt; omega
      simp only [Int.toNat_natCast]
      rw [Nat.add_sub_of_le hx1, Nat.mod_eq_of_lt hx'lt]
    rw [haddr] at hal
    have hsep : BeamcProofs.CertCheck.Region.Sep (ρ' x.1.val).toNat x.2.1.val x' 8 := by
      rcases hsc with hs | hct
      · exact Zn.stack_alloc _ _ _ _ hs hal.2
      · exact Zn.ctx_alloc _ _ _ _ hct hal.2
    have hx'lt : x' < 2 ^ 64 := by have := (ρ heap.val).isLt; omega
    have hbx : (BitVec.ofNat 64 x').toNat = x' := Nat.mod_eq_of_lt hx'lt
    unfold BeamcProofs.CertCheck.MemReadSem.ByteApart
    rcases hsep with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    · constructor <;> (rw [BitVec.toNat_sub, hbx]; omega)

/-- **The epoch's own valuation as a look asks it.** `(E', ρ')` is `coh_extend_val`'s, of the src walk's arena `a`. -/
theorem epochAt_of {f : BeamcCore.Opt.ssa.SsaFunction} {S : Nat → Prop} {V : Env} {psT q : P}
    (hc : BeamcProofs.CertCheck.Coh.Coh Zn RT ar st E ρ φ)
    (srt : BeamcProofs.CertCheck.SubstState.Below (ar, st)) (bm : BeamcProofs.CertCheck.SegStep.BelowM (ar, st))
    (rb : BeamcProofs.CertCheck.Region.RegionBelow st ar.nodes.val.length) (fF : EndFacts f S a)
    (pre : ar.nodes.val <+: a.nodes.val) {E' : WEnv}
    (pv : PathVal (wArena a) E' ρ') (hep : E'.epoch = st.epoch.val) (vs : ValSem f V a E') (es : EnvSpan S V psT.gc_epochs.val E')
    (al : AliveLive a psT st.epoch E')
    (one : ∀ p ∈ psT.lits.v.val, BeamcProofs.RouteB.Checker.MachInv.LitTrue ρ' p.1.val p.2 ∧
      LitFlag (wArena a) ρ' p.1.val)
    (old : ∀ x, x < ar.nodes.val.length → ρ' x = ρ x) (spE : E'.spEntry = E.spEntry) (ctxE : E'.ctx = E.ctx)
    (vle : E'.view.Le hv) (em : E'.memAt = E.memAt) {M : Memory}
    (hM : E.memAt st.epoch.val = some M) (src : SrcFreshNone V) (H : HeapTop RT hv Zn yl ar st) (r : RecOf psT st q) :
    ∃ Ew, EpochAt f V a q st.epoch Ew ρ' hv M ∧ Ew.view = trim hv M ∧ E'.view.Le Ew.view ∧
      Ew.memAt = E'.memAt ∧ Ew.literal = E'.literal := by
  obtain ⟨m, hm, inM⟩ := es.view
  have hM' : E'.memAt E'.epoch = some M := by rw [em, hep]; exact hM
  obtain rfl : m = M := Option.some.inj (hm.symm.trans hM')
  have le : E'.view.Le (trim hv m) := le_trim vle inM
  let Ew : WEnv := { E' with
    view := trim hv m
    termCmpWord := BeamcProofs.RouteB.E2.TermCmp.viewCmp V.names (fun _ _ _ _ => 0#64) }
  have pvw : PathVal (wArena a) Ew ρ' :=
    ⟨fun i hl hv => by
      obtain ⟨t, v, h1, h2⟩ := pv.value i hl hv
      exact ⟨t, v, h1, BeamcProofs.CertCheck.FinishBarrierWalk.laneRepr_mono le h2⟩,
      pv.imm, pv.fresh, pv.spEntry, pv.ctx, pv.csr, pv.callRet, pv.callExc, pv.literal, pv.xentry, pv.xret,
      pv.primDesc, pv.add, pv.sub, pv.band, pv.bor, pv.bxor, pv.mul, pv.shift, pv.load, pv.setCC, pv.opaqueOp,
      pv.loadNarrow⟩
  have vsw : ValSem f V a Ew := ⟨vs.sem, vs.typed, vs.denoteTyped⟩
  have esw : EnvSide S V Ew :=
    { view := ⟨m, hm, fun _ _ h => trim_mem h⟩
      lit := fun n v hs hn => by
        obtain ⟨w, hw, h⟩ := es.lit n v hs hn
        exact ⟨w, hw, BeamcProofs.CertCheck.FinishBarrierWalk.laneRepr_mono le h⟩
      ptr := es.ptr
      cmp := BeamcProofs.RouteB.E2.TermCmp.cmpLaw_of_viewCmp rfl }
  refine ⟨Ew, ⟨pvw, vsw, trim_le, by show E'.memAt st.epoch.val = some m; rw [em]; exact hM,
    fun lits alv hl ha seed hseed ar0 arW u w work work1 h ne pre nov x hx => ?_,
    fun lits alv hl ha y hy ar0 arW u w work work1 h ne pre nov x hx => ?_,
    fun e => by rw [r.slo, r.shi]; exact regionOK_of hc srt bm rb pre fF.1.1 pv fF.1.2.2.2.1 spE ctxE old hM H (r.now e),
    fun ne p hp e => by rw [r.slo, r.shi]; exact regionOK_of hc srt bm rb pre fF.1.1 pv fF.1.2.2.2.1 spE ctxE old hM H (r.past ne p hp e)⟩, rfl, le, rfl, rfl⟩
  all_goals have el := r.lits lits hl
  swap
  · obtain ⟨s, hs, h'⟩ := BeamcProofs.RouteB.Cut.Wexpand.wexpand_eq h
    have esy := (es.sub r.gcs).at_ (y := y.val) (by rw [hep]; exact hy)
    have vsy : ValSem f V a { E' with epoch := y.val } := ⟨vs.sem, vs.typed, vs.denoteTyped⟩
    refine BeamcProofs.CertCheck.FinishBarrierWalk.laneRepr_mono vle
      (BeamcProofs.RouteB.Cut.Wexpand.wexpand_from_at (BeamcProofs.RouteB.Cut.Word.pathVal_epoch pv y.val)
        fF.1.2.2.2.1 fF.1.2.2.1 vsy esy fF.2.2.2.2.1 src rfl (fun p hp => (one p (el ▸ hp)).1)
        (fun p hp => (one p (el ▸ hp)).2) (fun p hp => by rw [hs] at hp; cases hp) (fun z hz _ _ => ?_) h' ne pre
        nov hx)
    exact (al alv (r.alive alv ha) z (by rw [BeamcProofs.Ssa.deref_val] at hz; exact hz)).1
  refine BeamcProofs.RouteB.Cut.Wexpand.wexpand_from_at pvw fF.1.2.2.2.1 fF.1.2.2.1 vsw esw fF.2.2.2.2.1 src
    (show Ew.epoch = st.epoch.val from hep) (fun p hp => (one p (el ▸ hp)).1) (fun p hp => (one p (el ▸ hp)).2)
    hseed (fun y hy _ _ => ?_) h ne pre nov hx
  exact (al alv (r.alive alv ha) y (by rw [BeamcProofs.Ssa.deref_val] at hy; exact hy)).1

end

end BeamcProofs.CertCheck.MovedWords
