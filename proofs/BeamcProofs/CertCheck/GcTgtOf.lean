import BeamcProofs.CertCheck.EventStep
import BeamcProofs.CertCheck.FilterLits
import BeamcProofs.CertCheck.HomesWalk
import BeamcProofs.CertCheck.HeapZoneOf
import BeamcProofs.CertCheck.SlotRun

/-!
# `GcTgt` at a collection step, from what the collection did (GC-TGT)

`gcTgt_step` asks for `GcPremPin`, the machine half of the walk's `Gc` step. `gcPremPin_of_site` gives it from
`gcMach_of_site` (P3), with the checker's half discharged from the accepted walk:

* the literals the event keeps are GC-stable or tag tests at the base (`gc_lits_kept`, `litsKept_out`: `filter_lits` runs
  on the collected arena, the base is a prefix of it that holds every literal);
* the CSR homes are stable and no carried address reaches a value node (`HomesInv`);
* the root slots' addresses are machine trees at the base, since they are where the walk stands (`MachTree.mono`).

What is left names the machine: at each valuation, zones after the step with the collection's `GcSite` there, the lanes of
the roots, and the heap register's region (`gcTgt_of_site`'s `mach`). Consumer: `invBody_event_gc`'s `tgt`.
-/

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.CertCheck.CutWalk

open BeamcCore.CertCheck
open BeamcProofs.CertCheck.Walk (Facts)
open BeamcProofs.CertCheck.PendPin (Pend)
open BeamcProofs.RouteB.Checker.MachInv
open BeamcProofs.SsaSym.W
open BeamcProofs.CertCheck.Coh (Coh Good wArena_prefix)
open BeamcProofs.CertCheck.EvalStable (MachTree)
open BeamcProofs.CertCheck.ApplyGc (ubS)
open BeamcProofs.CertCheck.ApplyGcSpec (GcOut)
open BeamcProofs.CertCheck.WalkGcStep (GcPremPin HeapPrem Slots8)
open BeamcProofs.CertCheck.GcMachProd (GcSite LitsKept)
open BeamcProofs.CertCheck.FilterLits (LitsKeptS filter_lits_spec)
open BeamcProofs.CertCheck.HeapZoneOf (TermLane)
open BeamcProofs.CertCheck.HomesSp (HomesInv)
open BeamcProofs.CertCheck.SlotRun (seen_mem)
open BeamcProofs.Spec FullMachine

variable {World : Type}

/-- **What a `Gc` event keeps of the literals**: `filter_lits`' at the state it stands in. -/
theorem gc_lits_kept {s : opt_verify.seg.Segment} {ar ar2 : BeamcCore.Opt.ssa_sym.sym.Arena}
    {st st2 : certcheck_mach.MState} {ps ps' : certcheck_mach.path_check.P} {cur cur2 : certcheck_mach.Cursor} {k}
    (h : certcheck_mach.path_check.tgt_event ar s st ps cur (.Gc k) =
      ok ((opt_verify.VALID, none), ar2, st2, ps', cur2)) :
    LitsKeptS (wArena ar) st.epoch.val (ubS st) ps'.lits := by
  unfold certcheck_mach.path_check.tgt_event at h
  try simp only at h
  peel_bind h as ep with hep
  peel_bind h as L with hL
  peel_bind h as v1 with h1
  peel_bind h as l with hfl
  peel_bind h as b
  peel_bind h as v
  peel_bind h as prev
  peel_bind h as now
  peel_bind h as v3 with h3
  have e := Result.ok_injective h
  simp only [Prod.mk.injEq, true_and] at e
  obtain ⟨-, -, rfl, -⟩ := e
  exact filter_lits_spec hfl

/-- **The collected state against its base**: the base's arena is a prefix, the epoch the one the collection opened, the
unboxed table the base's. -/
theorem gcOut_final {R : Reads} {lits : certcheck_word.Lits} {ar ar1 ar2 arF : BeamcCore.Opt.ssa_sym.sym.Arena}
    {st st1 st2 stF : certcheck_mach.MState} {roots kept saved : Slice opt_verify.seg.Loc} {room : Std.U32} {en : Bool}
    (out : GcOut R lits ar st roots kept room en saved ar1 st1 ar2 st2 arF stF) :
    ar.nodes.val <+: ar1.nodes.val ∧ ar1.nodes.val <+: arF.nodes.val ∧ stF.epoch = st2.epoch ∧
      stF.unboxed = st1.unboxed := by
  obtain ⟨sv, carry, v, ep, er, T, G, Z, Mv, Pa, C, -, -, rfl, -, ch, -, -, -, g12, -, -, -, -, -, -, -, -, fin⟩ := out
  refine ⟨ch.1.1.1, ?_⟩
  rcases fin with ⟨rfl, rfl⟩ | ⟨-, -, i6, st4, hg, -, rfl⟩
  · exact ⟨g12.1, rfl, rfl⟩
  · have hs := (BeamcProofs.CertCheck.Rebuild.reg_get_holds hg).1
    exact ⟨g12.1.trans hs.1.1, hs.2.2.2.2.1, by
      have := hs.2.2.2.2.2
      simp only [BeamcProofs.CertCheck.Region.RegionSame] at this
      simp_all [BeamcProofs.CertCheck.ApplyGcSpec.gcState]⟩

/-- **The literals kept are kept at the base** (`gcMach_of_site`'s `lk`). -/
theorem litsKept_out {R : Reads} {lits : certcheck_word.Lits} {ar ar1 ar2 arF : BeamcCore.Opt.ssa_sym.sym.Arena}
    {st st1 st2 stF : certcheck_mach.MState} {roots kept saved : Slice opt_verify.seg.Loc} {room : Std.U32} {en : Bool}
    (out : GcOut R lits ar st roots kept room en saved ar1 st1 ar2 st2 arF stF)
    (hk : LitsKeptS (wArena arF) stF.epoch.val (ubS stF) lits) (wf : Arena.WF (wArena arF))
    (lb : ∀ p ∈ lits.v.val, p.1.val < ar.nodes.val.length) :
    LitsKept (wArena ar1) st2.epoch.val (ubS st1) lits := by
  obtain ⟨p0, p1, he, hu⟩ := gcOut_final out
  have h := hk.down (wArena_prefix p1) wf
    (fun p hp => by simpa [wArena] using Nat.lt_of_lt_of_le (lb p hp) p0.length_le)
  rw [he] at h
  have e : ubS stF = ubS st1 := by unfold ubS; rw [hu]
  rw [e] at h
  exact h.sound

/-- **`GcPremPin` from the collection's site** (P3's `gcMach_of_site`), the checker's half from the walk. -/
theorem gcPremPin_of_site {Zn Zn' : BeamcProofs.CertCheck.Region.Zones} {R R' : Reads}
    {hv hv' : BeamcProofs.Sim.HeapView} {ma : BeamcProofs.SsaSym.W.Openings} {pin : Nat → Option (BitVec 64)}
    {vn : Nat → Option (BeamcCore.Opt.ssa.ValType × FullVal)} {lits : certcheck_word.Lits}
    {ar arF ar0 : BeamcCore.Opt.ssa_sym.sym.Arena} {st stF : certcheck_mach.MState}
    {roots kept : Slice opt_verify.seg.Loc} {room : Std.U32} {en : Bool} {P P' : WEnv → Prop}
    (hom : HomesInv ar0 (ar, st)) (no : ar.overflow = false) (faF : Facts arF)
    (hk : LitsKeptS (wArena arF) stF.epoch.val (ubS stF) lits)
    (lb : ∀ p ∈ lits.v.val, p.1.val < ar.nodes.val.length) (s8 : Slots8 roots)
    (slotTree : ∀ ad w, opt_verify.seg.Loc.Mem ad w ∈ roots.val → ad.val < ar.nodes.val.length ∧
      MachTree (wArena ar) ad.val ∧ isFlagsLeaf ((wArena ar)[ad.val]?) = false)
    (memOpen : ma.Opens stF.epoch.val R'.mem hv')
    (hMv : ∀ m ∈ st.moved.val, m.1.val ≤ st.epoch.val)
    (mach : ∀ saved ar1 st1 ar2 st2, GcOut R lits ar st roots kept room en saved ar1 st1 ar2 st2 arF stF →
      TermLane ar2 roots st2.regs.val st2.mem.val vn ∧
      (∀ i w, (wArena ar1)[i]? = some w → BeamcProofs.CertCheck.Collect.unbVal (ubS st1) w = true →
        ∀ v, vn i ≠ some (.Term, v)) ∧
      (∃ csrW, GcSite Zn Zn' R R' hv hv' (pin := pin) vn roots saved ar1 st1 st2 csrW en P P') ∧
      (∀ b k w, 0 < w.val → BeamcProofs.CertCheck.Region.TermWord b k w st2 →
        (∃ ep' w' tag sz, ep'.val = st1.epoch.val + 1 ∧ (ep', w', b) ∈ st2.moved.val ∧
          ∃ known, certcheck_mach.known_terms ar st = ok known ∧ (w', tag, sz) ∈ known.val) →
        ∀ reg ∈ st2.regs.val, reg.2 = b →
          (R'.reg reg.1.val + k.bv).toNat + w.val ≤ 2 ^ 64 ∧
          Zn'.heap (R'.reg reg.1.val + k.bv).toNat w.val) ∧
      (∀ E ρ φ, Coh Zn R ar1 st1 E ρ φ → P E → E.valNode = vn →
        ∀ b k w, 0 < w.val → BeamcProofs.CertCheck.Region.TermWord b k w st2 →
          (∃ ep' w' tag sz, ep'.val = st1.epoch.val + 1 ∧ (ep', w', b) ∈ st2.moved.val ∧
            ∃ known, certcheck_mach.known_terms ar st = ok known ∧ (w', tag, sz) ∈ known.val) →
          ∀ u, BeamcProofs.CertCheck.ApplyGcMem.UncarriedSlot R ar1 st1 st1.epoch.val (ubS st1) roots u →
          (u.1, 8#u8, b) ∈ st2.mem.val → ar1.nodes.val.length ≤ b.val →
            (R'.mem.read64 (ρ u.1.val) + k.bv).toNat + w.val ≤ 2 ^ 64 ∧
            Zn'.heap (R'.mem.read64 (ρ u.1.val) + k.bv).toNat w.val) ∧
      (∀ E ρ φ, Coh Zn R ar1 st1 E ρ φ → P E → E.valNode = vn →
        ∀ e ∈ st2.mem.val, e.2.1 = 8#u8 →
          (∃ ad, opt_verify.seg.Loc.Mem ad 8#u8 ∈ roots.val ∧ Good R ar1 st1 ad e.1) →
          (ρ e.1.val).toNat + 8 ≤ 2 ^ 64 ∧ Zn.stack (ρ e.1.val).toNat 8) ∧
      ((st1.heap_reg != ssa_sym.sym.NONE) = true → room > 0#u32 →
        ∀ i6 st4, certcheck_mach.reg_get ar2 st2 st1.heap_reg = ok (i6, arF, st4) → HeapPrem Zn' R' arF st4 stF)) :
    GcPremPin Zn Zn' R R' hv hv' ma pin vn lits ar st roots kept room en arF stF P P' := by
  refine ⟨s8, BeamcProofs.CertCheck.HomesWalk.gcPremHomes_of_inv hom no, fun saved ar1 st1 ar2 st2 out => ?_⟩
  obtain ⟨lane, unb, ⟨csrW, site⟩, movedZone, movedSlotZone, rootSlotStack, heap⟩ := mach _ _ _ _ _ out
  obtain ⟨p0, -, he, -⟩ := gcOut_final out
  refine ⟨?_, heap⟩
  intro fa
  obtain ⟨homes, addrNoVal⟩ := BeamcProofs.CertCheck.HomesWalk.gcBaseHomes_of_inv hom out fa.2.2.1
  refine BeamcProofs.CertCheck.GcMachProd.gcMach_of_site (pin := pin) (csrW := csrW) out s8 homes (fun ad w hm => ?_)
    (litsKept_out out hk faF.1 lb) (fun E _ _ _ _ evn => by subst evn; exact lane)
    (fun E _ _ _ _ evn i w hw hu ht => ?_) addrNoVal (by rw [← he]; exact memOpen) site hMv movedZone movedSlotZone rootSlotStack fa
  · obtain ⟨hl, mt, fl⟩ := slotTree ad w hm
    refine ⟨mt.mono (wArena_prefix p0), ?_⟩
    rw [BeamcProofs.CertCheck.Extend.old_at (wArena_prefix p0) (by simpa [wArena] using hl)]
    exact fl
  · obtain ⟨-, v, hv⟩ := ht
    rw [evn] at hv
    exact unb i w hw hu v hv

/-- **`GcTgt` at a collection step, from the collection's site**: `gcTgt_step` with its `prem` discharged but for the
machine's half `mach` (P3's `SegprodGcSite.gcSite_collect*` / `gcSite_keep`, `HeapZoneOf.heapZone_*`,
`GcOpening.heapPrem_zonesOf`). -/
theorem gcTgt_of_site {Vo : (Nat → Option (BeamcCore.Opt.ssa.ValType × FullVal)) → (Nat → Option (BitVec 64)) → Prop}
    {X : CutCtx World} {entryCsr entryCsr' : Nat → BitVec 64} {pin : EntryPin} {W : SegCalls} {ci : Std.Usize}
    {cm : Nat → Nat → Option BeamcProofs.Sim.Memory} {ma : BeamcProofs.SsaSym.W.Openings}
    {σt σt' : BeamcProofs.Sim.MachEv.State World} {s : opt_verify.seg.Segment} {choices : Slice Std.U32}
    {y : BeamcProofs.RouteB.Checker.Walk.WState} {psT ps' : certcheck_mach.path_check.P}
    {ar ar2 ar0 : BeamcCore.Opt.ssa_sym.sym.Arena} {st st2 : certcheck_mach.MState}
    {cur cur2 : certcheck_mach.Cursor} {k}
    (hi : BeamcProofs.RouteB.Checker.Walk.Iter s choices y (ar, st, cur, .Gc k, false))
    (hte : certcheck_mach.path_check.tgt_event ar s st psT cur (.Gc k) =
      ok ((opt_verify.VALID, none), ar2, st2, ps', cur2))
    {stp : opt_verify.seg.SymStep} {sp rm : Std.U32} {ro ke : alloc.vec.Vec opt_verify.seg.Loc}
    (hstp : s.steps.val[y.2.2.1.step.val]? = some stp) (hk : stp.kind = .Gc sp ro ke rm)
    (fa : Facts ar) (nnv : BeamcProofs.CertCheck.Extend.NoNewVal (wArena y.1) (wArena ar))
    (sia : BeamcProofs.CertCheck.Walk.InArena (ar, st))
    (hom : HomesInv ar0 (y.1, y.2.1)) (no : y.1.overflow = false)
    (ba : BeamcProofs.CertCheck.SubstState.Below (y.1, y.2.1))
    (pf : BeamcProofs.CertCheck.PendPin.PendFree psT psT.lits (y.1, y.2.1))
    (hcs : ∀ b ∈ y.2.1.ctx_slots.val, (∃ k, y.1.nodes.val[b.val]? = some (.Val k)) → ¬ Pend psT b.val)
    (pendVal : ∀ x, Pend psT x → (∃ v, y.1.nodes.val[x]? = some (.Val v)) ∨
      ∃ j, y.1.nodes.val[x]? = some (.Fresh j))
    (hMv : ∀ m ∈ y.2.1.moved.val, m.1.val ≤ y.2.1.epoch.val)
    (lb : ∀ p ∈ psT.lits.v.val, p.1.val < y.1.nodes.val.length) (s8 : Slots8 (alloc.vec.Vec.deref ro))
    (slotTree : ∀ ad w, opt_verify.seg.Loc.Mem ad w ∈ (alloc.vec.Vec.deref ro).val → ad.val < y.1.nodes.val.length ∧
      MachTree (wArena y.1) ad.val ∧ isFlagsLeaf ((wArena y.1)[ad.val]?) = false)
    (memOpen : ma.Opens st.epoch.val σt'.m.mem (BeamcProofs.Sim.MachEv.heapView X.arch X.prog σt'))
    (mach : ∀ Zn vn npin, Vo vn npin →
      BeamcProofs.CertCheck.Walk.CohAtP (CutEnvV X entryCsr pin ma Zn npin y psT) Zn (Reads.ofState (seen X W ci σt y).m)
        (BeamcProofs.Sim.MachEv.heapView X.arch X.prog σt) cm ma vn npin psT.lits (y.1, y.2.1) →
      BeamcProofs.CertCheck.ZonesIn.ZonesIn X.mabi σt Zn → ∃ Zn' mv,
      BeamcProofs.CertCheck.ZonesIn.ZonesIn X.mabi σt' Zn' ∧
      (∀ x w, mv x = some w → (∃ e ∈ st2.mem.val, e.2.2.val = x) ∧
        ∀ E ρ φ, Coh Zn'
          (Reads.ofState (seen X W ci σt' (ar2, st2, cur2, certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true)).m)
          ar2 st2 E ρ φ → E.spEntry = pin.sp → ρ x = w) ∧
      ∀ saved ar1 st1 ar3 st3, GcOut (Reads.ofState (seen X W ci σt y).m) ps'.lits y.1 y.2.1 (alloc.vec.Vec.deref ro)
          (alloc.vec.Vec.deref ke) rm (sp != ssa_sym.sym.NONE) saved ar1 st1 ar3 st3 ar st →
        TermLane ar3 (alloc.vec.Vec.deref ro) st3.regs.val st3.mem.val vn ∧
        (∀ i w, (wArena ar1)[i]? = some w → BeamcProofs.CertCheck.Collect.unbVal (ubS st1) w = true →
          ∀ v, vn i ≠ some (.Term, v)) ∧
        (∃ csrW, GcSite Zn Zn' (Reads.ofState (seen X W ci σt y).m)
          (Reads.ofState (seen X W ci σt' (ar2, st2, cur2, certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true)).m)
          (BeamcProofs.Sim.MachEv.heapView X.arch X.prog σt) (BeamcProofs.Sim.MachEv.heapView X.arch X.prog σt') (pin := npin) vn
          (alloc.vec.Vec.deref ro) saved ar1 st1 st3 csrW (sp != ssa_sym.sym.NONE)
          (CutEnvV X entryCsr pin ma Zn npin y psT)
          (CutEnvV X entryCsr' pin ma Zn'
            (gcPinH ps' npin st2
              (Reads.ofState (seen X W ci σt' (ar2, st2, cur2, certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true)).m) mv)
            (ar2, st2, cur2, certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true) ps')) ∧
        (∀ b k w, 0 < w.val → BeamcProofs.CertCheck.Region.TermWord b k w st3 →
          (∃ ep' w' tag sz, ep'.val = st1.epoch.val + 1 ∧ (ep', w', b) ∈ st3.moved.val ∧
            ∃ known, certcheck_mach.known_terms y.1 y.2.1 = ok known ∧ (w', tag, sz) ∈ known.val) →
          ∀ reg ∈ st3.regs.val, reg.2 = b →
            ((Reads.ofState (seen X W ci σt' (ar2, st2, cur2, certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true)).m).reg reg.1.val + k.bv).toNat + w.val ≤ 2 ^ 64 ∧
            Zn'.heap ((Reads.ofState (seen X W ci σt' (ar2, st2, cur2, certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true)).m).reg reg.1.val + k.bv).toNat w.val) ∧
        (∀ E ρ φ, Coh Zn (Reads.ofState (seen X W ci σt y).m) ar1 st1 E ρ φ →
          CutEnvV X entryCsr pin ma Zn npin y psT E → E.valNode = vn →
          ∀ b k w, 0 < w.val → BeamcProofs.CertCheck.Region.TermWord b k w st3 →
            (∃ ep' w' tag sz, ep'.val = st1.epoch.val + 1 ∧ (ep', w', b) ∈ st3.moved.val ∧
              ∃ known, certcheck_mach.known_terms y.1 y.2.1 = ok known ∧ (w', tag, sz) ∈ known.val) →
            ∀ u, BeamcProofs.CertCheck.ApplyGcMem.UncarriedSlot (Reads.ofState (seen X W ci σt y).m) ar1 st1 st1.epoch.val (ubS st1) (alloc.vec.Vec.deref ro) u →
            (u.1, 8#u8, b) ∈ st3.mem.val → ar1.nodes.val.length ≤ b.val →
              ((Reads.ofState (seen X W ci σt' (ar2, st2, cur2, certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true)).m).mem.read64 (ρ u.1.val) + k.bv).toNat + w.val ≤ 2 ^ 64 ∧
              Zn'.heap ((Reads.ofState (seen X W ci σt' (ar2, st2, cur2, certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true)).m).mem.read64 (ρ u.1.val) + k.bv).toNat w.val) ∧
        (∀ E ρ φ, Coh Zn (Reads.ofState (seen X W ci σt y).m) ar1 st1 E ρ φ →
          CutEnvV X entryCsr pin ma Zn npin y psT E → E.valNode = vn →
          ∀ e ∈ st3.mem.val, e.2.1 = 8#u8 →
            (∃ ad, opt_verify.seg.Loc.Mem ad 8#u8 ∈ (alloc.vec.Vec.deref ro).val ∧
              Good (Reads.ofState (seen X W ci σt y).m) ar1 st1 ad e.1) →
            (ρ e.1.val).toNat + 8 ≤ 2 ^ 64 ∧ Zn.stack (ρ e.1.val).toNat 8) ∧
        ((st1.heap_reg != ssa_sym.sym.NONE) = true → rm > 0#u32 →
          ∀ i6 st4, certcheck_mach.reg_get ar3 st3 st1.heap_reg = ok (i6, ar, st4) → HeapPrem Zn'
            (Reads.ofState (seen X W ci σt' (ar2, st2, cur2, certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true)).m)
            ar st4 st)) :
    GcTgt Vo X entryCsr entryCsr' pin W ci cm ma σt σt' y
      (ar2, st2, cur2, certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true) psT ps' := by
  have sub := (gc_event_same (Reads.ofState (seen X W ci σt y).m) hte).2.2
  refine gcTgt_step hi hte hstp hk fa nnv sia (fun Zn vn npin vo hco hz => ?_)
    (pend_gc_step (Reads.ofState (seen X W ci σt y).m) hi hte hstp hk fa ba hom pf hcs pendVal hMv).1 hMv
  obtain ⟨Zn', mv, hz', hmvF, m⟩ := mach Zn vn npin vo hco hz
  refine ⟨Zn', mv, hz', hmvF, gcPremPin_of_site hom no fa (gc_lits_kept hte) (fun p hp => lb p (sub p hp)) s8 slotTree ?_ hMv m⟩
  refine ⟨?_, memOpen.2⟩
  show _ = some (seen X W ci σt' _).m.mem
  rw [seen_mem]; exact memOpen.1

end BeamcProofs.CertCheck.CutWalk
