import BeamcProofs.CertCheck.BranchEvent
import BeamcProofs.CertCheck.ExcVn
import BeamcProofs.CertCheck.SrcBarPart
import BeamcProofs.CertCheck.CutEventBarrier
import BeamcProofs.CertCheck.PendBifCmp
import BeamcProofs.CertCheck.FrameKept
import BeamcProofs.CertCheck.ZonesDrop
import BeamcProofs.CertCheck.MovedRec

/-!
# The events of the cut walk, put together (EVENT-STEP; LV)

* `invBody_event_gc`: a `Gc` event (a collection step or `B_BIFCMP`), from the target's valuation in the new
  epoch (`GcTgt`) and `srcPart_gc`.
* `pend_gc_step`: the pending results stay out of the state at a collection step.
* `gcTgt_step`, `gcTgt_bifcmp`: `GcTgt` at the two steps, from the machine's half.
* `invBody_event_barrier`: a barrier, from its source half (`srcPart_barrier`) and its target half (`BarTgt`).
* `invBody_event`: every event, from the premises of the one that happened.
* `event_cases`: an accepted event that restarts the walk is a barrier, a collection or a branch: a path's
  end does not restart it, and a produced segment has no failure test.
-/

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.CertCheck.CutWalk

open BeamcCore.CertCheck
open BeamcProofs.CertCheck.Walk (Facts CohAtP AliveIn)
open BeamcProofs.CertCheck.WalkRecord
open BeamcProofs.CertCheck.CmpProphecyRun (slotOf)
open BeamcProofs.CertCheck.PendPin (Pend PendFree)
open BeamcProofs.RouteB.Checker.MachInv
open BeamcProofs.SsaSym.W
open BeamcProofs.SsaSym (valLane)
open BeamcProofs.SsaSym.Ext (absArena)
open BeamcProofs.RouteB.Cut.Word (ArOK)
open BeamcProofs.Spec FullMachine

variable {World : Type}

/-- **The target's half of a `Gc` event**: the walk's valuation before it (`Vo`: `ValOf`, what `InvBody` knows of
its value map and pins) gives one of the epoch it opens, with the same value meanings, the pending
results' pins, and the word of a tail BIF's result while it is alive. The entry words after it are `entryCsr'`: a
collection moves the caller's roots in the callee-saved registers' homes (CSR-PHYSREG-ROOT). -/
def GcTgt (Vo : (Nat → Option (BeamcCore.Opt.ssa.ValType × FullVal)) → (Nat → Option (BitVec 64)) → Prop)
    (X : CutCtx World) (entryCsr entryCsr' : Nat → BitVec 64) (pin : EntryPin) (W : SegCalls) (ci : Std.Usize)
    (cm : Nat → Nat → Option BeamcProofs.Sim.Memory) (ma : Nat → Option BeamcProofs.Sim.Memory)
    (σt σt' : BeamcProofs.Sim.MachEv.State World) (y y' : BeamcProofs.RouteB.Checker.Walk.WState)
    (psT ps' : certcheck_mach.path_check.P) : Prop :=
  ∀ Zn vn npin, Vo vn npin → CohAtP (CutEnvV X entryCsr pin ma Zn npin y psT) Zn (Reads.ofState (seen X W ci σt y).m)
      (BeamcProofs.Sim.MachEv.heapView X.arch X.prog σt) cm ma vn npin psT.lits (y.1, y.2.1) →
    BeamcProofs.CertCheck.ZonesIn.ZonesIn X.mabi σt Zn →
    ∃ Zn' npin', CohAtP (CutEnvV X entryCsr' pin ma Zn' npin' y' ps') Zn' (Reads.ofState (seen X W ci σt' y').m)
        (BeamcProofs.Sim.MachEv.heapView X.arch X.prog σt') cm ma vn npin' ps'.lits (y'.1, y'.2.1) ∧
      BeamcProofs.CertCheck.ZonesIn.ZonesIn X.mabi σt' Zn' ∧ (∀ x, Pend ps' x → npin' x = npin x) ∧
      ∀ (r : Std.U32) v, (∃ f, y'.1.nodes.val[r.val]? = some (.Fresh f)) → AliveNode ps' y'.2.1.epoch.val r →
        LeftWord (BeamcProofs.Sim.MachEv.heapView X.arch X.prog σt) npin r v →
        LeftWord (BeamcProofs.Sim.MachEv.heapView X.arch X.prog σt') npin' r v

/-- **The names of moved values over an event that opens an epoch** (MOVED-OK; proved in `MovedCrossOf.lean`): the epoch behind it
closes at the walk's valuation there, and each name the collection gave represents what its old word did, in the register
that holds it. Asked where every register's node of the new state is pinned; `vn'`: the value map the walk goes on
with (`excVn` at a call). -/
def MovedCross (X : CutCtx World) (entryCsr entryCsr' : Nat → BitVec 64) (pin : EntryPin) (c : Nat)
    (cm : Std.Usize → BeamcProofs.CertCheck.PendPin.PathCm)
    (ma : Std.Usize → BeamcProofs.CertCheck.PendPin.PathMa)
    (pw : Std.Usize → BeamcProofs.CertCheck.PendPin.PathRets) (W : SegCalls)
    (σs : State World) (σt σt' : BeamcProofs.Sim.MachEv.State World) (pi ci : Std.Usize)
    (ar0 : BeamcCore.Opt.ssa_sym.sym.Arena) (w0 : Std.U64) (y y' : BeamcProofs.RouteB.Checker.Walk.WState)
    (psT ps' : certcheck_mach.path_check.P) : Prop :=
  ∀ Zn vn npin vn' Zn' npin',
    ValOf X c σs (BeamcProofs.Sim.MachEv.heapView X.arch X.prog σt) pi ci ar0 w0 (pw pi ar0 w0) y psT vn npin →
    CohAtP (CutEnvV X entryCsr pin (ma pi ar0 w0) Zn npin y psT) Zn (Reads.ofState (seen X W ci σt y).m)
      (BeamcProofs.Sim.MachEv.heapView X.arch X.prog σt) (cm pi ar0 w0) (ma pi ar0 w0) vn npin psT.lits
      (y.1, y.2.1) →
    BeamcProofs.CertCheck.ZonesIn.ZonesIn X.mabi σt Zn →
    MovedInv X pi ci ar0 w0 vn y.1 y.2.1.moved.val y.2.1.epoch npin
      (BeamcProofs.Sim.MachEv.heapView X.arch X.prog σt) (ma pi ar0 w0) →
    CohAtP (CutEnvV X entryCsr' pin (ma pi ar0 w0) Zn' npin' y' ps') Zn' (Reads.ofState (seen X W ci σt' y').m)
      (BeamcProofs.Sim.MachEv.heapView X.arch X.prog σt') (cm pi ar0 w0) (ma pi ar0 w0) vn' npin' ps'.lits
      (y'.1, y'.2.1) →
    (∀ r x, RegHolds y'.2.1 r x → ∃ b, npin' x = some b) →
    MovedInv X pi ci ar0 w0 vn y'.1 y'.2.1.moved.val y'.2.1.epoch npin'
      (BeamcProofs.Sim.MachEv.heapView X.arch X.prog σt') (ma pi ar0 w0)

open Classical in
/-- The pins `npin`, and the word of its register at any other node a register holds. -/
noncomputable def holdPin (npin : Nat → Option (BitVec 64)) (st : certcheck_mach.MState) (R : Reads) (x : Nat) :
    Option (BitVec 64) :=
  (npin x).or (if h : ∃ r, RegHolds st r x then some (R.reg (Classical.choose h)) else none)

theorem holdPin_of {npin : Nat → Option (BitVec 64)} {st : certcheck_mach.MState} {R : Reads} {x : Nat} {w : BitVec 64}
    (h : npin x = some w) : holdPin npin st R x = some w := by
  simp only [holdPin, h, Option.some_or]

theorem holdPin_held {npin : Nat → Option (BitVec 64)} {st : certcheck_mach.MState} {R : Reads} {r x : Nat}
    (h : RegHolds st r x) : ∃ b, holdPin npin st R x = some b := by
  rcases e : npin x with _ | w
  · have hr : ∃ r, RegHolds st r x := ⟨r, h⟩
    refine ⟨R.reg (Classical.choose hr), ?_⟩
    simp only [holdPin, e, Option.none_or]
    rw [dif_pos hr]
  · exact ⟨w, holdPin_of e⟩

/-- Each pin `holdPin` adds is forced. -/
theorem holdPin_forced {npin : Nat → Option (BitVec 64)} {ar : BeamcCore.Opt.ssa_sym.sym.Arena}
    {st : certcheck_mach.MState} {R : Reads} {Zn : BeamcProofs.CertCheck.Region.Zones}
    (bl : BeamcProofs.CertCheck.SubstState.Below (ar, st)) (x : Nat) (w : BitVec 64) (h : holdPin npin st R x = some w) :
    npin x = some w ∨ BeamcProofs.CertCheck.Walk.Forced Zn R (ar, st) x w := by
  rcases e : npin x with _ | w0
  · right
    simp only [holdPin, e, Option.none_or] at h
    split at h
    · rename_i hr
      have hs := Classical.choose_spec hr
      cases h
      exact ⟨bl.2.1 _ _ hs, fun E ρ φ hc => (hc.hm.regs _ _ hs).symm⟩
    · cases h
  · rw [holdPin_of e] at h
    exact .inl h

/-- **`StepSrc.event` at a `Gc` event**: the source stays, the epoch closes on both sides. -/
theorem invBody_event_gc (gcG : GcGrows) {X : CutCtx World} {entryCsr entryCsr' : Nat → BitVec 64} {pin : EntryPin}
    {c : Nat} {cm : Std.Usize → BeamcProofs.CertCheck.PendPin.PathCm}
    {ma : Std.Usize → BeamcProofs.CertCheck.PendPin.PathMa}
    {pw : Std.Usize → BeamcProofs.CertCheck.PendPin.PathRets} {W : SegCalls}
    {σs : State World} {σt σt' : BeamcProofs.Sim.MachEv.State World} {pi ci : Std.Usize}
    {ar0 : BeamcCore.Opt.ssa_sym.sym.Arena} {w0 : Std.U64} (hA : Accepted X pi ci ar0 w0) {i : Nat}
    {y : BeamcProofs.RouteB.Checker.Walk.WState} {psT : certcheck_mach.path_check.P}
    {lits : certcheck_word.Lits} (ht : TgtAt X pi ci ar0 w0 i y psT lits)
    (hpc : pi.val < X.cert.cut.paths.val.length) (hsg : ci.val < X.segs.val.length)
    {ar ar2 : BeamcCore.Opt.ssa_sym.sym.Arena} {st st2 : certcheck_mach.MState}
    {cur cur2 : certcheck_mach.Cursor} {ps' : certcheck_mach.path_check.P} {k}
    (hb : InvBody X entryCsr pin c cm ma pw W σs σt pi ci ar0 w0 y psT)
    (hi : BeamcProofs.RouteB.Checker.Walk.Iter X.segs.val[ci.val]
      (alloc.vec.Vec.deref X.cert.cut.paths.val[pi.val].g_arms) y (ar, st, cur, .Gc k, false))
    (hte : certcheck_mach.path_check.tgt_event ar X.segs.val[ci.val] st psT cur (.Gc k) =
      ok ((opt_verify.VALID, none), ar2, st2, ps', cur2))
    (fa : Facts y.1) (lk : X.LinkOk) (lf : X.LitFacts)
    (termL : ∀ w v, BeamcProofs.Sim.LaneRepr (BeamcProofs.Sim.MachEv.heapView X.arch X.prog σt) .Term w v →
      valLane v = .Term)
    (tgt : GcTgt (ValOf X c σs (BeamcProofs.Sim.MachEv.heapView X.arch X.prog σt) pi ci ar0 w0 (pw pi ar0 w0) y psT)
      X entryCsr entryCsr' pin W ci (cm pi ar0 w0) (ma pi ar0 w0) σt σt' y
      (ar2, st2, cur2, certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true) psT ps')
    (mc : MovedCross X entryCsr entryCsr' pin c cm ma pw W σs σt σt' pi ci ar0 w0 y
      (ar2, st2, cur2, certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true) psT ps')
    (pf : PendFree ps' ps'.lits (ar2, st2)) (al : AliveIn ar2 ps' st2.epoch)
    (hctx : σt'.proc.ctxAddr = σt.proc.ctxAddr) (sm : SlotMem (cm pi ar0 w0) st2 σt')
    (tpc : TgtPc X W pin ci σt' (ar2, st2, cur2, certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true)) :
    InvBody X entryCsr' pin c cm ma pw W σs σt' pi ci ar0 w0
      (ar2, st2, cur2, certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true) ps' := by
  obtain ⟨Zn, vn, npin, hco, hzi, ⟨hpx, vnl, -, nf, mvi⟩, hpp, ⟨-, hal⟩, hsrc, -⟩ := hb
  replace hsrc := srcPart_of_stop (Reads.ofState σt.m) ht hpc hsg hi (.inr (.inl ⟨_, rfl⟩)) hsrc
  obtain ⟨Zn', npin0, hco0, hzi', keep0, left0⟩ := tgt Zn vn npin (valOf_of hsrc hpp vnl nf) hco hzi
  -- the nodes the new state's registers hold are pinned to their words, for the names of moved values
  obtain ⟨npin', hnp⟩ : ∃ f, f = holdPin npin0 st2 (Reads.ofState (seen X W ci σt'
    (ar2, st2, cur2, certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true)).m) := ⟨_, rfl⟩
  have more : ∀ x w, npin0 x = some w → npin' x = some w := fun x w h => by rw [hnp]; exact holdPin_of h
  have hco' := BeamcProofs.CertCheck.Walk.CohAtP.imp
    (Q := CutEnvV X entryCsr' pin (ma pi ar0 w0) Zn' npin'
      (ar2, st2, cur2, certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true) ps')
    (fun _ h => ⟨h.1, { h.2 with known := ⟨h.2.known.1.pins more, h.2.known.2⟩ }⟩)
    (BeamcProofs.CertCheck.Walk.CohAtP.repin (pin' := npin') hco0 fun x w h => by
      rw [hnp] at h; exact holdPin_forced hco0.1 x w h)
  have pre : y.1.nodes.val <+: ar2.nodes.val :=
    rtg_grow (Reads.ofState (seen X W ci σt y).m) gcG
      (b := ((ar2, st2, cur2, certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true), ps'))
      ((Relation.ReflTransGen.single (.iter (ps := psT) hi)).tail (.event hte)) (.inl rfl)
  have hbars' : ps'.bars = psT.bars := by
    cases tgt_event_rec (Reads.ofState (seen X W ci σt y).m) hte with
    | same ng _ _ _ => exact absurd rfl (ng _)
    | lit _ _ _ ng _ _ _ _ _ _ _ => exact absurd rfl (ng _)
    | gc _ _ _ _ _ _ _ _ h _ _ => exact h
  have hbars : ∀ b ∈ psT.bars.val, b ∈ ps'.bars.val := fun b hb => by rw [hbars']; exact hb
  have hres := BeamcProofs.CertCheck.ResVal.tgtEvent_barRes hte
  have keep : ∀ x, Pend ps' x → npin' x = npin x := fun x hx => by
    obtain ⟨_, w, -, -, hw⟩ := hpp x (BeamcProofs.CertCheck.PendPin.Pend.of_push hres hbars hx)
    rw [hw]
    exact more x w ((keep0 x hx).trans hw)
  have mvi' := mc Zn vn npin vn Zn' npin' (valOf_of hsrc hpp vnl nf) hco hzi mvi hco' fun r x h => by
    rw [hnp]; exact holdPin_held h
  have hnf2 : BeamcProofs.CertCheck.FactDefs.NodeFacts ar2 st2 vn := by
    have hrun := BeamcProofs.RouteB.Checker.Walk.iter_running hi
    have hgc_eq : ar2 = ar ∧ st2 = st := by
      obtain ⟨ep, -, -, h1, -⟩ := BeamcProofs.CertCheck.AliveStep.gc_alive hte
      obtain ⟨-, -, ha, hs, -⟩ := BeamcProofs.CertCheck.AliveCollect.gc_table hte h1
      exact ⟨ha, hs⟩
    obtain ⟨rfl, rfl⟩ := hgc_eq
    have hMvY := (BeamcProofs.CertCheck.MovedRec.tgtAt_upTo (Reads.ofState σt.m) ht hrun).1
    have hkt_iter : BeamcProofs.CertCheck.FactDefs.FactsKept y.2.1 st2 ∨
        ∃ stp roots kept room en, X.segs.val[ci.val].steps.val[y.2.2.1.step.val]? = some stp ∧
          (∃ sp ro ke rm, stp.kind = .Gc sp ro ke rm) ∧
          certcheck_mach.apply_gc y.1 y.2.1 roots kept room en = ok (true, ar2, st2) := by
      unfold BeamcProofs.RouteB.Checker.Walk.Iter at hi
      rw [hrun] at hi
      rcases hs : X.segs.val[ci.val].steps.val[y.2.2.1.step.val]? with _ | stp
      · have e : st2 = y.2.1 := (iter_nostep hi hs).2
        exact .inl (.of_eq ⟨by rw [e], by rw [e]⟩)
      · rcases BeamcProofs.CertCheck.TagsWalk.iter_facts (Reads.ofState σt.m) X.segs.val[ci.val]
            (alloc.vec.Vec.deref X.cert.cut.paths.val[pi.val].g_arms) stp hi hs
            (fun _ _ h => by cases h) with
          ⟨-, ⟨-, hf⟩ | ⟨roots, kept, room, en, hgc, hg⟩⟩ | ⟨-, _, _, _, he, _⟩
        · exact .inl hf
        · exact .inr ⟨stp, roots, kept, room, en, rfl, hgc, hg⟩
        · cases he
    rcases hkt_iter with hf | ⟨stp, roots, kept, room, en, -, -, hg⟩
    · exact nf.keep hf pre
    · obtain ⟨saved, ar1, st1, ar2', st2', sv, carry, v, ep, er, T, G, Z, Mv, Pa, -, -, hst2', ⟨-, hl2r⟩,
        ch, -, -, -, g12, hlen, hreg, hG, -, hZ, -, -, hfin⟩ :=
        BeamcProofs.CertCheck.ApplyGcSpec.apply_gc_spec (lits := ⟨alloc.vec.Vec.new _⟩) (Reads.ofState σt.m) hg
      have eh1 := BeamcProofs.CertCheck.TagsWalk.step_facts (a := (y.1, y.2.1)) (b := (ar1, st1)) ch.1
      have hep1 : st1.epoch = y.2.1.epoch := ch.1.2.2.2.2.1
      have hMv1 : ∀ m ∈ st1.moved.val, m.1.val ≤ st1.epoch.val := by
        rw [eh1.2.1, hep1]; exact hMvY
      have noF : ar2.overflow = false :=
        (hco'.2.2.2.2.choose_spec.choose_spec.choose_spec.1).noOvf
      have p2F : ar2'.nodes.val <+: ar2.nodes.val := by
        rcases hfin with ⟨rfl, rfl⟩ | ⟨-, -, i6, st4, hrg, -, rfl⟩
        · exact List.prefix_refl _
        · exact (BeamcProofs.CertCheck.Rebuild.reg_get_holds hrg).1.1.1
      have hno2 : ar2'.overflow = false := by
        cases h : ar2'.overflow
        · rfl
        · rcases hfin with ⟨rfl, rfl⟩ | ⟨-, -, i6, st4, hrg, -, rfl⟩
          · rw [h] at noF; cases noF
          · rw [(BeamcProofs.CertCheck.Rebuild.reg_get_holds hrg).1.1.2 h] at noF; cases noF
      have moved_fresh : ∀ {ep' w0 x : Std.U32}, ep'.val = st1.epoch.val + 1 → (ep', w0, x) ∈ Mv.val →
          ar1.nodes.val.length ≤ x.val ∧ x.val < ar2'.nodes.val.length ∧
            ∃ k, ar2'.nodes.val[x.val]? = some (.Fresh k) := by
        intro ep' w0 x hep' hm
        obtain ⟨-, nw, hnw, hall⟩ := hl2r
        have hmnw : (ep', w0, x) ∈ nw := by
          rw [hnw] at hm
          rcases List.mem_append.mp hm with h0 | h1
          · have hle0 := hMv1 _ h0; dsimp only at hle0; omega
          · exact h1
        obtain ⟨-, hne, j, hj, hj', h1v, h2v, -⟩ := hall _ hmnw
        dsimp only at hne h1v h2v
        rcases (hreg j hj hj').2 with ⟨heq, -⟩ | hf
        · rw [h1v, h2v] at heq; exact absurd heq.symm hne
        · obtain ⟨hge, kf, hkf⟩ := hf hno2
          rw [h2v] at hge hkf
          exact ⟨hge, (List.getElem?_eq_some_iff.mp hkf).1, kf, hkf⟩
      have nf1 : BeamcProofs.CertCheck.FactDefs.NodeFacts ar1 st1 vn :=
        nf.keep (.of_eq eh1.1) ch.1.1.1
      have nf2' : BeamcProofs.CertCheck.FactDefs.NodeFacts ar2' st2' vn := by
        subst hst2'
        refine ⟨fun e he => ?_, fun e he => ?_, fun e he => ?_, fun t vt hv hvn => ⟨?_, ?_⟩⟩
        · rcases hG e he with ⟨h1, -⟩ | ⟨ep', w, _, hep', hm, -, -⟩
          · exact Nat.lt_of_lt_of_le (nf1.tagsIn e h1) g12.1.length_le
          · exact (moved_fresh hep' hm).2.1
        · rcases hZ e he with ⟨h1, -⟩ | ⟨ep', w, _, hep', hm, -, -⟩
          · exact Nat.lt_of_lt_of_le (nf1.sizesIn e h1) g12.1.length_le
          · exact (moved_fresh hep' hm).2.1
        · rcases hZ e he with ⟨h1, -⟩ | ⟨ep', w, tag, hep', hm, ⟨kn, hkt, hmem⟩, -⟩
          · exact nf1.sizesPos e h1
          · have hkm := BeamcProofs.CertCheck.FinishBarrier.known_terms_mem_full hkt (w, tag, e.2) hmem
            rcases BeamcProofs.CertCheck.HeapZoneOf.size_of_entry hkm.2.2.2 with h0 | ⟨es, hes, -, hes2⟩
            · rw [h0]
            · dsimp only at hes2; rw [← hes2]
              exact nf1.sizesPos es (by rw [eh1.1.2]; simpa [BeamcProofs.Ssa.deref_val] using hes)
        · rintro e he rfl
          rcases hG e he with ⟨h1, -⟩ | ⟨ep', w, _, hep', hm, -, -⟩
          · have hlt : e.1.val < (wArena ar1).length := by simpa [wArena] using nf1.tagsIn e h1
            have hv1 : ((wArena ar1)[e.1.val]?.any BeamcProofs.SsaSym.W.isValueNode) = true := by
              rwa [BeamcProofs.CertCheck.AddSound.prefix_getElem? (BeamcProofs.CertCheck.Coh.wArena_prefix g12.1)
                (List.getElem?_eq_getElem hlt), ← List.getElem?_eq_getElem hlt] at hv
            exact (nf1.val e.1 vt hv1 hvn).1 e h1 rfl
          · obtain ⟨-, -, kf, hkf⟩ := moved_fresh hep' hm
            have hwf := BeamcProofs.CertCheck.Rebuild.w_plain hkf (by simp [decodeLeaf])
            rw [hwf] at hv; simp [BeamcProofs.SsaSym.W.isValueNode, ofExtracted] at hv
        · rintro e he rfl
          rcases hZ e he with ⟨h1, -⟩ | ⟨ep', w, _, hep', hm, -, -⟩
          · have hlt : e.1.val < (wArena ar1).length := by simpa [wArena] using nf1.sizesIn e h1
            have hv1 : ((wArena ar1)[e.1.val]?.any BeamcProofs.SsaSym.W.isValueNode) = true := by
              rwa [BeamcProofs.CertCheck.AddSound.prefix_getElem? (BeamcProofs.CertCheck.Coh.wArena_prefix g12.1)
                (List.getElem?_eq_getElem hlt), ← List.getElem?_eq_getElem hlt] at hv
            exact (nf1.val e.1 vt hv1 hvn).2 e h1 rfl
          · obtain ⟨-, -, kf, hkf⟩ := moved_fresh hep' hm
            have hwf := BeamcProofs.CertCheck.Rebuild.w_plain hkf (by simp [decodeLeaf])
            rw [hwf] at hv; simp [BeamcProofs.SsaSym.W.isValueNode, ofExtracted] at hv
      rcases hfin with ⟨rfl, rfl⟩ | ⟨-, -, i6, st4, hrg, -, rfl⟩
      · exact nf2'
      · have e4 := BeamcProofs.CertCheck.TagsWalk.step_facts (BeamcProofs.CertCheck.Rebuild.reg_get_holds hrg).1
        exact nf2'.keep (.of_eq e4.1) p2F
  exact ⟨Zn', vn, npin', hco', hzi', ⟨hpx.trans hctx.symm, vnl, sm, hnf2, mvi'⟩,
    hpp.of_push pre hres hbars keep, ⟨pf, al⟩,
    .inl <| srcPart_gc (Reads.ofState (seen X W ci σt y).m) gcG hA ht (BeamcProofs.RouteB.Checker.Walk.iter_running hi) hpc hsg hi hte
      hsrc lk lf hco fa hal termL (fun r v hf ha hl => by
        obtain ⟨w, hw, hl'⟩ := left0 r v hf ha hl
        exact ⟨w, more _ _ hw, hl'⟩), tpc⟩

/-- A `Gc` event leaves the arena and the state as the step left them, and only drops literals. -/
theorem gc_event_same {s : opt_verify.seg.Segment} {ar ar2 : BeamcCore.Opt.ssa_sym.sym.Arena}
    {st st2 : certcheck_mach.MState} {ps ps' : certcheck_mach.path_check.P}
    {cur cur2 : certcheck_mach.Cursor} {k} (R : Reads)
    (h : certcheck_mach.path_check.tgt_event ar s st ps cur (.Gc k) =
      ok ((opt_verify.VALID, none), ar2, st2, ps', cur2)) :
    ar2 = ar ∧ st2 = st ∧ ∀ p ∈ ps'.lits.v.val, p ∈ ps.lits.v.val := by
  obtain ⟨ep, -, -, h1, -⟩ := BeamcProofs.CertCheck.AliveStep.gc_alive h
  obtain ⟨-, -, ha, hs, -⟩ := BeamcProofs.CertCheck.AliveCollect.gc_table h h1
  refine ⟨ha, hs, ?_⟩
  cases tgt_event_rec R h with
  | same ng _ _ _ => exact absurd rfl (ng _)
  | lit _ _ _ ng _ _ _ _ _ _ _ => exact absurd rfl (ng _)
  | gc _ _ _ _ _ _ _ _ _ sub _ => exact sub

theorem gc_src_proj_words {s : opt_verify.seg.Segment} {ar ar2 : BeamcCore.Opt.ssa_sym.sym.Arena}
    {st st2 : certcheck_mach.MState} {ps ps' : certcheck_mach.path_check.P}
    {cur cur2 : certcheck_mach.Cursor} {k}
    (h : certcheck_mach.path_check.tgt_event ar s st ps cur (.Gc k) =
      ok ((opt_verify.VALID, none), ar2, st2, ps', cur2)) :
    ps'.src_proj_words = ps.src_proj_words := by
  unfold certcheck_mach.path_check.tgt_event at h
  try simp only at h
  peel_bind h as ep; peel_bind h as L; peel_bind h as v1; peel_bind h as l
  peel_bind h as b; peel_bind h as v; peel_bind h as prev; peel_bind h as now; peel_bind h as v3
  have e := Result.ok_injective h
  simp only [Prod.mk.injEq, true_and] at e
  obtain ⟨-, -, rfl, -⟩ := e
  rfl

/-- **The pending results at a collection step**: out of the collection's states (`PendOK`), and still out of
the walk's state after it. `hom`: the CSR homes' invariant along the walk (HomesInv). -/
theorem pend_gc_step (R : Reads) {s : opt_verify.seg.Segment} {choices : Slice Std.U32}
    {y : BeamcProofs.RouteB.Checker.Walk.WState} {psT ps' : certcheck_mach.path_check.P}
    {ar ar2 : BeamcCore.Opt.ssa_sym.sym.Arena} {st st2 : certcheck_mach.MState}
    {cur cur2 : certcheck_mach.Cursor} {k}
    (hi : BeamcProofs.RouteB.Checker.Walk.Iter s choices y (ar, st, cur, .Gc k, false))
    (hte : certcheck_mach.path_check.tgt_event ar s st psT cur (.Gc k) =
      ok ((opt_verify.VALID, none), ar2, st2, ps', cur2))
    {stp : opt_verify.seg.SymStep} {sp rm : Std.U32} {ro ke : alloc.vec.Vec opt_verify.seg.Loc}
    (hstp : s.steps.val[y.2.2.1.step.val]? = some stp) (hk : stp.kind = .Gc sp ro ke rm)
    (fa : Facts ar) (ba : BeamcProofs.CertCheck.SubstState.Below (y.1, y.2.1))
    {arH : BeamcCore.Opt.ssa_sym.sym.Arena}
    (hom : BeamcProofs.CertCheck.HomesSp.HomesInv arH (y.1, y.2.1))
    (pf : PendFree psT psT.lits (y.1, y.2.1))
    (pendVal : ∀ x, Pend psT x → ∃ v, y.1.nodes.val[x]? = some (.Val v))
    (hMv : ∀ m ∈ y.2.1.moved.val, m.1.val ≤ y.2.1.epoch.val) :
    (∀ saved ar1 st1 ar3 st3, BeamcProofs.CertCheck.ApplyGcSpec.GcOut R ps'.lits
      y.1 y.2.1 (alloc.vec.Vec.deref ro) (alloc.vec.Vec.deref ke) rm (sp != ssa_sym.sym.NONE) saved ar1 st1
      ar3 st3 ar st → BeamcProofs.CertCheck.WalkGcStep.PendOK (Pend ps') ps'.lits ar1 st1 st3) ∧
    PendFree ps' ps'.lits (ar2, st2) := by
  obtain ⟨rfl, rfl, sub⟩ := gc_event_same R hte
  have hbars : ps'.bars = psT.bars := by
    obtain ⟨-, -, -, -, -, -, -, h, -⟩ := BeamcProofs.CertCheck.AliveStep.gc_alive hte
    exact h
  have down : ∀ x, Pend ps' x → Pend psT x := fun x hx =>
    BeamcProofs.CertCheck.PendPin.Pend.of_push (BeamcProofs.CertCheck.ResVal.tgtEvent_barRes hte)
      (fun b hb => by rw [hbars]; exact hb) hx
  have hrun := BeamcProofs.RouteB.Checker.Walk.iter_running hi
  obtain ⟨ay, sy, cy, ey, run⟩ := y
  simp only at hrun
  subst hrun
  have happ := BeamcProofs.CertCheck.WalkGcStep.iter_applyGc s choices stp hi hstp
    (fun _ _ e => by cases e) hk
  have hspw := gc_src_proj_words hte
  have pf' : PendFree psT ps'.lits (ay, sy) := ⟨pf.1, fun p hp => pf.2.1 p (sub p hp), pf.2.2⟩
  have hMv1 : ∀ {saved ar1 st1 ar3 st3 arO stO}, BeamcProofs.CertCheck.ApplyGcSpec.GcOut R ps'.lits
      ay sy (alloc.vec.Vec.deref ro) (alloc.vec.Vec.deref ke) rm (sp != ssa_sym.sym.NONE) saved ar1 st1
      ar3 st3 arO stO → ∀ m ∈ st1.moved.val, m.1.val ≤ st1.epoch.val := fun out => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, -, -, -, -, ch, -⟩ := out
    have hm := (BeamcProofs.CertCheck.TagsWalk.step_facts ch.1).2.1
    have he := ch.1.2.2.2.2.1
    rw [hm, he]; exact hMv
  refine ⟨fun saved ar1 st1 ar3 st3 out x hx =>
    (BeamcProofs.CertCheck.PendCollect.pend_gcOut out fa ba hom pf' pendVal (hMv1 out)).1 x (down x hx), ?_⟩
  obtain ⟨_, _, _, _, _, out⟩ := BeamcProofs.CertCheck.ApplyGcSpec.apply_gc_spec (lits := ps'.lits) R happ
  have h := (BeamcProofs.CertCheck.PendCollect.pend_gcOut out fa ba hom pf' pendVal (hMv1 out)).2
  exact ⟨h.1.monoL fun i hn hp => hn (down i hp),
    fun p hp => (h.2.1 p hp).monoL fun i hn hp => hn (down i hp),
    fun q hq => (h.2.2 q (by rw [← hspw]; exact hq)).monoL fun i hn hp => hn (down i hp)⟩

/-- **The pending results stay out of the state at `B_BIFCMP`.** -/
theorem pend_bifcmp_step (R : Reads) (gcG : GcGrows) {s : opt_verify.seg.Segment} {choices : Slice Std.U32}
    {y : BeamcProofs.RouteB.Checker.Walk.WState} {psT ps' : certcheck_mach.path_check.P}
    {ar ar2 : BeamcCore.Opt.ssa_sym.sym.Arena} {st st2 : certcheck_mach.MState}
    {cur cur2 : certcheck_mach.Cursor} {k}
    (hi : BeamcProofs.RouteB.Checker.Walk.Iter s choices y (ar, st, cur, .Gc k, false))
    (hte : certcheck_mach.path_check.tgt_event ar s st psT cur (.Gc k) =
      ok ((opt_verify.VALID, none), ar2, st2, ps', cur2))
    {stp : opt_verify.seg.SymStep} {imm args} {ro : alloc.vec.Vec opt_verify.seg.Loc}
    (hstp : s.steps.val[y.2.2.1.step.val]? = some stp)
    (hk : stp.kind = .Barrier mach_verify.segprod.B_BIFCMP imm args ro)
    (ba : BeamcProofs.CertCheck.SubstState.Below (y.1, y.2.1))
    (swf : BeamcProofs.CertCheck.Walk.SegWF (wArena y.1) (alloc.vec.Vec.deref stp.writes))
    (pf : PendFree psT psT.lits (y.1, y.2.1)) : PendFree ps' ps'.lits (ar2, st2) := by
  obtain ⟨rfl, rfl, sub⟩ := gc_event_same R hte
  have hbars : ps'.bars = psT.bars := by
    obtain ⟨-, -, -, -, -, -, -, h, -⟩ := BeamcProofs.CertCheck.AliveStep.gc_alive hte
    exact h
  have down : ∀ x, Pend ps' x → Pend psT x := fun x hx =>
    BeamcProofs.CertCheck.PendPin.Pend.of_push (BeamcProofs.CertCheck.ResVal.tgtEvent_barRes hte)
      (fun b hb => by rw [hbars]; exact hb) hx
  have gr := walkRun_grow R gcG (barGrows gcG) ((WalkRun.refl (ps0 := psT)).iter hi)
    (.inr fun _ h => by cases h)
  have hrun := BeamcProofs.RouteB.Checker.Walk.iter_running hi
  obtain ⟨ay, sy, cy, ey, run⟩ := y
  simp only at hrun
  subst hrun
  have cv := BeamcProofs.CertCheck.PendCollect.cov_bifcmp R s choices stp hi hstp hk
    (fun _ e => by cases e) (fun _ => ba) swf pf.1
  have hspw := gc_src_proj_words hte
  exact ⟨cv.monoL fun i hn hp => hn (down i hp),
    fun p hp => ((pf.2.1 p (sub p hp)).mono gr).monoL fun i hn hp => hn (down i hp),
    fun q hq => ((pf.2.2 q (by rw [← hspw]; exact hq)).mono gr).monoL fun i hn hp => hn (down i hp)⟩

open Classical in
/-- The pins after a collection: the pending results keep theirs. -/
noncomputable def gcPin (ps' : certcheck_mach.path_check.P) (npin : Nat → Option (BitVec 64)) (x : Nat) :
    Option (BitVec 64) :=
  if Pend ps' x then npin x else none

open Classical in
/-- The pins after a collection: the pending results keep theirs, and any other node held by a register of `st'`
is pinned to that register's word (so moved `Fresh` nodes kept in registers remain pinned across the epoch). -/
noncomputable def gcPinH (ps' : certcheck_mach.path_check.P) (npin : Nat → Option (BitVec 64))
    (st' : certcheck_mach.MState) (R' : Reads) (x : Nat) : Option (BitVec 64) :=
  if Pend ps' x then npin x
  else if h : ∃ r, RegHolds st' r x then some (R'.reg (Classical.choose h)) else none

/-- A `Gc` step's event names the step. -/
theorem iter_gc_step (s : opt_verify.seg.Segment) (choices : Slice Std.U32)
    {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena} {st st' : certcheck_mach.MState} {cur cur' : certcheck_mach.Cursor}
    {ev : certcheck_mach.Ev} {k : Std.U32} {run' : Bool} (stp : opt_verify.seg.SymStep)
    (h : certcheck_mach.next_event_loop.body s choices ar st cur ev true =
      ok (ControlFlow.cont (ar', st', cur', .Gc k, run'))) (hstp : s.steps.val[cur.step.val]? = some stp)
    {sp ro ke rm} (hk : stp.kind = .Gc sp ro ke rm) : k = cur.step := by
  unfold certcheck_mach.next_event_loop.body at h
  simp only [↓reduceIte, lift, bind_ok] at h
  split at h
  · have e := Result.ok_injective h
    simp at e
  split at h
  · have e := Result.ok_injective h
    simp at e
  obtain ⟨stp', hidx, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨hlt, rfl⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hidx
  have hcv : (UScalar.cast .Usize cur.step).val = cur.step.val :=
    UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by scalar_tac)
  have e2 : s.steps.val[(UScalar.cast .Usize cur.step).val]? = some stp := by rw [hcv]; exact hstp
  have est : s.steps.val[(UScalar.cast .Usize cur.step).val] = stp := by
    rw [List.getElem?_eq_getElem hlt] at e2; exact Option.some.inj e2
  rw [est, hk] at h
  dsimp only at h
  obtain ⟨⟨b, ar1, st1⟩, hw, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  change (if b = true then _ else _) = ok (ControlFlow.cont (ar', st', cur',
    certcheck_mach.Ev.Gc k, run')) at h
  split at h
  · have e := Result.ok_injective h
    simp only [ControlFlow.cont.injEq, Prod.mk.injEq, certcheck_mach.Ev.Gc.injEq] at e
    exact e.2.2.2.1.symm
  · have e := Result.ok_injective h
    simp at e

/-- **`GcTgt` at a collection step**: P1 / P3's `cohAtP_applyGc_keepPend` from the walk's environment in the
old epoch to the one in the new (`GcPremPin`'s `P'`, whose live set is `aliveVal_gc`'s). -/
theorem gcTgt_step {Vo : (Nat → Option (BeamcCore.Opt.ssa.ValType × FullVal)) → (Nat → Option (BitVec 64)) → Prop}
    {X : CutCtx World} {entryCsr entryCsr' : Nat → BitVec 64} {pin : EntryPin} {W : SegCalls} {ci : Std.Usize}
    {cm : Nat → Nat → Option BeamcProofs.Sim.Memory} {ma : Nat → Option BeamcProofs.Sim.Memory}
    {σt σt' : BeamcProofs.Sim.MachEv.State World} {s : opt_verify.seg.Segment} {choices : Slice Std.U32}
    {y : BeamcProofs.RouteB.Checker.Walk.WState} {psT ps' : certcheck_mach.path_check.P}
    {ar ar2 : BeamcCore.Opt.ssa_sym.sym.Arena} {st st2 : certcheck_mach.MState}
    {cur cur2 : certcheck_mach.Cursor} {k}
    (hi : BeamcProofs.RouteB.Checker.Walk.Iter s choices y (ar, st, cur, .Gc k, false))
    (hte : certcheck_mach.path_check.tgt_event ar s st psT cur (.Gc k) =
      ok ((opt_verify.VALID, none), ar2, st2, ps', cur2))
    {stp : opt_verify.seg.SymStep} {sp rm : Std.U32} {ro ke : alloc.vec.Vec opt_verify.seg.Loc}
    (hstp : s.steps.val[y.2.2.1.step.val]? = some stp) (hk : stp.kind = .Gc sp ro ke rm)
    (fa : Facts ar) (nnv : BeamcProofs.CertCheck.Extend.NoNewVal (wArena y.1) (wArena ar))
    (sia : BeamcProofs.CertCheck.Walk.InArena (ar, st))
    (prem : ∀ Zn vn npin, Vo vn npin → BeamcProofs.CertCheck.ZonesIn.ZonesIn X.mabi σt Zn → ∃ Zn',
      BeamcProofs.CertCheck.ZonesIn.ZonesIn X.mabi σt' Zn' ∧
      BeamcProofs.CertCheck.WalkGcStep.GcPremPin Zn Zn' (Reads.ofState (seen X W ci σt y).m) (Reads.ofState (seen X W ci σt' (ar2, st2, cur2, certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true)).m)
        (BeamcProofs.Sim.MachEv.heapView X.arch X.prog σt)
        (BeamcProofs.Sim.MachEv.heapView X.arch X.prog σt') ma npin vn ps'.lits y.1 y.2.1
        (alloc.vec.Vec.deref ro) (alloc.vec.Vec.deref ke) rm (sp != ssa_sym.sym.NONE) ar st
        (CutEnvV X entryCsr pin ma Zn npin y psT)
        (CutEnvV X entryCsr' pin ma Zn'
          (gcPinH ps' npin st2
            (Reads.ofState (seen X W ci σt' (ar2, st2, cur2, certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true)).m))
          (ar2, st2, cur2, certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true) ps'))
    (pok : ∀ saved ar1 st1 ar3 st3, BeamcProofs.CertCheck.ApplyGcSpec.GcOut (Reads.ofState (seen X W ci σt y).m) ps'.lits
      y.1 y.2.1 (alloc.vec.Vec.deref ro) (alloc.vec.Vec.deref ke) rm (sp != ssa_sym.sym.NONE) saved ar1 st1
      ar3 st3 ar st → BeamcProofs.CertCheck.WalkGcStep.PendOK (Pend ps') ps'.lits ar1 st1 st3)
    (hMv : ∀ m ∈ y.2.1.moved.val, m.1.val ≤ y.2.1.epoch.val) :
    GcTgt Vo X entryCsr entryCsr' pin W ci cm ma σt σt' y
      (ar2, st2, cur2, certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true) psT ps' := by
  classical
  intro Zn vn npin vo hco hzi
  obtain ⟨Zn', hzi', pr⟩ := prem Zn vn npin vo hzi
  obtain ⟨rfl, rfl, sub⟩ := gc_event_same (Reads.ofState (seen X W ci σt y).m) hte
  have hrun := BeamcProofs.RouteB.Checker.Walk.iter_running hi
  obtain ⟨ay, sy, cy, ey, run⟩ := y
  simp only at hrun
  subst hrun
  have happ := BeamcProofs.CertCheck.WalkGcStep.iter_applyGc s choices stp hi hstp
    (fun _ _ e => by cases e) hk
  obtain rfl := iter_gc_step s choices stp hi hstp hk
  refine ⟨Zn', gcPinH ps' npin st2 (Reads.ofState (seen X W ci σt' (ar2, st2, cur2, certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true)).m),
    ?_, hzi', fun x hx => by simp [gcPinH, hx], fun r v hf ⟨e, alv, he, ha, hr⟩ _ =>
    (BeamcProofs.CertCheck.AliveCollect.gc_fresh_dead hte hstp hk hf he ha hr).elim⟩
  have hco0 := BeamcProofs.CertCheck.WalkGcStep.cohAtP_applyGc_keepPend
    (BeamcProofs.CertCheck.Walk.frameStable_walkEnvS _ _ _ _ _ _ _ _ _)
    (BeamcProofs.CertCheck.Walk.frameStable_walkEnvS _ _ _ _ _ _ _ _ _) _ _ happ (hco.lits_sub sub) fa nnv sia (Pend ps') pr
    pok (BeamcProofs.CertCheck.Walk.pendStable_walkEnvS fun _ h => h.2.2) hMv
  exact BeamcProofs.CertCheck.Walk.CohAtP.repin hco0 fun x w h => by
    unfold gcPinH at h
    by_cases hp : Pend ps' x
    · left; rw [if_pos hp] at h; simp [hp, h]
    · right
      rw [if_neg hp] at h
      split at h
      · rename_i hr
        have hs := Classical.choose_spec hr
        cases h
        exact ⟨hco0.1.2.1 _ _ hs, fun E ρ φ hc => (hc.hm.regs _ _ hs).symm⟩
      · cases h

/-- **`GcTgt` at `B_BIFCMP`**: the epoch opens in the memory after the comparison, with the environment
unchanged (`coh`: BIFCMP-WALK, `FrameKept.cohAtP_bifcmp_row`), and the nodes alive are the old ones
(`AliveCollect.aliveVal_bifcmp`, B3). The epoch opens without room (`room`), so the walk drops its allocation zone: of
the heap limit after the runtime's comparison nothing is asked (`ZonesDrop.zonesIn_dropAlloc`). -/
theorem gcTgt_bifcmp (gcG : GcGrows) {Vo : (Nat → Option (BeamcCore.Opt.ssa.ValType × FullVal)) → (Nat → Option (BitVec 64)) → Prop}
    {X : CutCtx World} {entryCsr : Nat → BitVec 64} {pin : EntryPin} {W : SegCalls} {ci : Std.Usize}
    {cm : Nat → Nat → Option BeamcProofs.Sim.Memory} {ma : Nat → Option BeamcProofs.Sim.Memory}
    {σt σt' : BeamcProofs.Sim.MachEv.State World} {s : opt_verify.seg.Segment} {choices : Slice Std.U32}
    {y : BeamcProofs.RouteB.Checker.Walk.WState} {psT ps' : certcheck_mach.path_check.P}
    {ar ar2 : BeamcCore.Opt.ssa_sym.sym.Arena} {st st2 : certcheck_mach.MState}
    {cur cur2 : certcheck_mach.Cursor} {k}
    (hi : BeamcProofs.RouteB.Checker.Walk.Iter s choices y (ar, st, cur, .Gc k, false))
    (hte : certcheck_mach.path_check.tgt_event ar s st psT cur (.Gc k) =
      ok ((opt_verify.VALID, none), ar2, st2, ps', cur2))
    (hb : certcheck_mach.path_check.bifcmp_step s k = ok true)
    (hep : y.2.1.epoch.val + 1 = st.epoch.val) (terms : st.terms = y.2.1.terms) (al : AliveIn y.1 psT y.2.1.epoch)
    (coh : ∀ Zn vn npin, Vo vn npin → CohAtP (CutEnvV X entryCsr pin ma Zn npin y psT) Zn (Reads.ofState (seen X W ci σt y).m)
        (BeamcProofs.Sim.MachEv.heapView X.arch X.prog σt) cm ma vn npin psT.lits (y.1, y.2.1) →
      BeamcProofs.CertCheck.ZonesIn.ZonesIn X.mabi σt Zn →
      CohAtP (CutEnvV X entryCsr pin ma Zn npin y psT) Zn (Reads.ofState (seen X W ci σt' (ar2, st2, cur2, certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true)).m)
        (BeamcProofs.Sim.MachEv.heapView X.arch X.prog σt) cm ma vn npin psT.lits (ar, st))
    (view : (BeamcProofs.Sim.MachEv.heapView X.arch X.prog σt).Le
      (BeamcProofs.Sim.MachEv.heapView X.arch X.prog σt'))
    (off : BeamcProofs.Sim.MachEv.OffInMem X.prog σt') (memOpen : ma st.epoch.val = some σt'.m.mem)
    (room : ¬ st.room > 0#i64) (zones : ∀ Zn, BeamcProofs.CertCheck.ZonesIn.ZonesIn X.mabi σt Zn →
      BeamcProofs.CertCheck.ZonesIn.ZonesIn X.mabi σt' (BeamcProofs.CertCheck.ZonesDrop.dropAlloc Zn)) :
    GcTgt Vo X entryCsr entryCsr pin W ci cm ma σt σt' y
      (ar2, st2, cur2, certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true) psT ps' := by
  intro Zn vn npin vo hco hzi
  obtain ⟨rfl, rfl, sub⟩ := gc_event_same (Reads.ofState (seen X W ci σt y).m) hte
  have pre : y.1.nodes.val <+: ar2.nodes.val :=
    rtg_grow (Reads.ofState (seen X W ci σt y).m) gcG (b := ((ar2, st2, cur, certcheck_mach.Ev.Gc k, false), psT))
      (Relation.ReflTransGen.single (.iter (ps := psT) hi)) (.inr fun _ h => by cases h)
  have old := BeamcProofs.CertCheck.AliveCollect.aliveVal_bifcmp hte hb hep
  refine ⟨BeamcProofs.CertCheck.ZonesDrop.dropAlloc Zn, npin, ?_, zones Zn hzi, fun _ _ => rfl, fun r v _ _ ⟨w, hw, hr⟩ =>
    ⟨w, hw, BeamcProofs.CertCheck.FinishBarrierWalk.laneRepr_mono view hr⟩⟩
  refine ((BeamcProofs.CertCheck.ZonesDrop.cohAtP_dropAlloc room (coh Zn vn npin vo hco hzi)).viewMono view |>.setEpoch
    (P' := CutEnvV X entryCsr pin ma (BeamcProofs.CertCheck.ZonesDrop.dropAlloc Zn) npin
      (ar2, st2, cur2, certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true) ps') st2.epoch.val
    fun E _ _ vw em hE => ⟨hE.1, BeamcProofs.CertCheck.Walk.EpochEnv.opens em memOpen
      (fun a x hx => BeamcProofs.RouteB.Cut.Word.heapView_in_mem off a x (vw.1 a x hx)) hE.2.sees
      (fun u hu => hE.2.live u ((old u hu).back al pre)) ⟨hE.2.known.1.keep pre terms (fun _ => rfl)
        (BeamcProofs.CertCheck.TagsWalk.iter_factsKept_of_not_gc (y' := (ar2, st2, cur, certcheck_mach.Ev.Gc k, false)) (Reads.ofState σt.m) hi (fun _ _ h => by cases h)
        (fun _ _ _ _ h => by cases h) (fun stp hstp sp ro ke rm hk => by
          have hi' : certcheck_mach.next_event_loop.body s choices y.1 y.2.1 y.2.2.1 y.2.2.2.1 true =
              ok (ControlFlow.cont (ar2, st2, cur, certcheck_mach.Ev.Gc k, false)) := by
            have hrun := BeamcProofs.RouteB.Checker.Walk.iter_running hi
            unfold BeamcProofs.RouteB.Checker.Walk.Iter at hi
            rwa [hrun] at hi
          have ek := iter_gc_step s choices stp hi' hstp hk
          subst ek
          unfold certcheck_mach.path_check.bifcmp_step at hb
          obtain ⟨ci', hci', hb⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hb
          dsimp only at hb
          split at hb
          · simp at hb
          · obtain ⟨i3, hi3, hb⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hb
            obtain ⟨stp', hidx, hb⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hb
            obtain ⟨hlt, rfl⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hidx
            have hcv : i3.val = y.2.2.1.step.val := by
              simpa [lift] using congrArg UScalar.val (Result.ok_injective hi3).symm
            have e2 : s.steps.val[i3.val]? = some stp := by rw [hcv]; exact hstp
            have est : s.steps.val[i3.val] = stp := by
              rw [List.getElem?_eq_getElem hlt] at e2; exact Option.some.inj e2
            rw [est, hk] at hb
            cases Result.ok_injective hb)), hE.2.known.2.next (BeamcProofs.CertCheck.WalkRecord.tgt_event_gcs hte).1 hep
        ⟨_, memOpen, fun a x hx => BeamcProofs.RouteB.Cut.Word.heapView_in_mem off a x (vw.1 a x hx)⟩⟩⟩).lits_sub sub

/-- **An accepted event that restarts the walk** is a barrier, a `Gc` event or a branch. -/
theorem event_cases {s : opt_verify.seg.Segment} {ar ar2 : BeamcCore.Opt.ssa_sym.sym.Arena}
    {st st2 : certcheck_mach.MState} {ps ps1 : certcheck_mach.path_check.P}
    {cur cur2 : certcheck_mach.Cursor} {ev : certcheck_mach.Ev}
    (h : certcheck_mach.path_check.tgt_event ar s st ps cur ev =
      ok ((opt_verify.VALID, none), ar2, st2, ps1, cur2))
    (nobad : ∀ k, ev ≠ .Bad k) (nofail : ∀ a b d, ev ≠ .Fails a b d) :
    (∃ a b d e, ev = .Barrier a b d e) ∨ (∃ k, ev = .Gc k) ∨ ∃ a b d, ev = .Branch a b d := by
  cases ev with
  | Barrier a b d e => exact .inl ⟨a, b, d, e, rfl⟩
  | Gc k => exact .inr (.inl ⟨k, rfl⟩)
  | Branch a b d => exact .inr (.inr ⟨a, b, d, rfl⟩)
  | Fails a b d => exact absurd rfl (nofail a b d)
  | Bad k => exact absurd rfl (nobad k)
  | End a e =>
    unfold certcheck_mach.path_check.tgt_event at h
    have e := Result.ok_injective h
    simp at e

/-! ## The barrier, both sides -/

open Classical in
/-- The pins after a barrier: the pending results keep theirs (`fz` pins the call's fresh results among
them), and a node a register of the new state holds takes that register's word: so a tail BIF's result, a
`Fresh` node in the return register, is pinned to the returned word (`LeftWord`). -/
noncomputable def barPin (ps' : certcheck_mach.path_check.P) (npin fz : Nat → Option (BitVec 64))
    (st2 : certcheck_mach.MState) (R' : Reads) (mv : Nat → Option (BitVec 64) := fun _ => none)
    (x : Nat) : Option (BitVec 64) :=
  if Pend ps' x then (npin x).or (fz x)
  else if h : ∃ r, RegHolds st2 r x then some (R'.reg (Classical.choose h)) else mv x

/-- A node held by register `r` is pinned to its word. -/
theorem barPin_forced {ps' : certcheck_mach.path_check.P} {npin fz : Nat → Option (BitVec 64)}
    {ar2 : BeamcCore.Opt.ssa_sym.sym.Arena} {st2 : certcheck_mach.MState} {R' : Reads}
    {mv : Nat → Option (BitVec 64)}
    {Zn' : BeamcProofs.CertCheck.Region.Zones} (sia : BeamcProofs.CertCheck.Walk.InArena (ar2, st2)) :
    ∀ x w, ¬ Pend ps' x → (∃ r, RegHolds st2 r x) → barPin ps' npin fz st2 R' mv x = some w →
      BeamcProofs.CertCheck.Walk.Forced Zn' R' (ar2, st2) x w := by
  intro x w hp hr h
  unfold barPin at h
  rw [if_neg hp, dif_pos hr] at h
  have hs := Classical.choose_spec hr
  cases h
  exact ⟨sia.1.2.1 _ _ hs, fun E ρ φ hc => (hc.hm.regs _ _ hs).symm⟩

open Classical in
/-- **The target's half of a barrier event**: from every valuation of the walk at the barrier, the call's
collection as `CPrem` asks (`P'` the environment of the epoch it opens), the new zones the machine's. The value map is
`excVn`'s: at a call that raised, a paired result means the raw word. -/
def BarTgt (Vo : (Nat → Option (BeamcCore.Opt.ssa.ValType × FullVal)) → (Nat → Option (BitVec 64)) → Prop)
    (X : CutCtx World) (entryCsr entryCsr' : Nat → BitVec 64) (pin : EntryPin) (W : SegCalls) (ci : Std.Usize)
    (cm : Nat → Nat → Option BeamcProofs.Sim.Memory) (ma : Nat → Option BeamcProofs.Sim.Memory)
    (σt σt' : BeamcProofs.Sim.MachEv.State World) (seg : opt_verify.seg.Segment)
    (y y' : BeamcProofs.RouteB.Checker.Walk.WState) (ar : BeamcCore.Opt.ssa_sym.sym.Arena)
    (st : certcheck_mach.MState) (cur : certcheck_mach.Cursor) (step : Std.U32)
    (psT ps' : certcheck_mach.path_check.P) : Prop :=
  ∀ Zn vn npin, Vo vn npin → CohAtP (CutEnvV X entryCsr pin ma Zn npin y psT) Zn (Reads.ofState (seen X W ci σt y).m)
      (BeamcProofs.Sim.MachEv.heapView X.arch X.prog σt) cm ma vn npin psT.lits (ar, st) →
    BeamcProofs.CertCheck.ZonesIn.ZonesIn X.mabi σt Zn →
    ∃ Zn' fz mv, BeamcProofs.CertCheck.EventBarrier.CPrem (Zn := Zn)
        (hv := BeamcProofs.Sim.MachEv.heapView X.arch X.prog σt) (cm := cm) (Pend ps') (Reads.ofState (seen X W ci σt y).m)
        (Reads.ofState (seen X W ci σt' y').m) Zn' (BeamcProofs.Sim.MachEv.heapView X.arch X.prog σt') ma
        (excVn psT ps' npin vn) npin fz ps'.lits ar
        seg st psT cur step y'.1 y'.2.1 y'.2.2.1 (CutEnvV X entryCsr pin ma Zn npin y psT)
        (CutEnvV X entryCsr' pin ma Zn' (barPin ps' npin fz y'.2.1 (Reads.ofState (seen X W ci σt' y').m) mv) y' ps') mv ∧
      BeamcProofs.CertCheck.ZonesIn.ZonesIn X.mabi σt' Zn' ∧
      BeamcProofs.CertCheck.FactDefs.NodeFacts y'.1 y'.2.1 (excVn psT ps' npin vn)

/-- **`StepSrc.event` at a barrier**, from its two halves: the source's (`src`, `srcPart_barrier`'s
conclusion for every valuation) and the target's (`tgt`). -/
theorem invBody_event_barrier (bgc : BarrierGcGrowsP) {X : CutCtx World} {entryCsr entryCsr' : Nat → BitVec 64}
    {pin : EntryPin} {c : Nat} {cm : Std.Usize → BeamcProofs.CertCheck.PendPin.PathCm}
    {ma : Std.Usize → BeamcProofs.CertCheck.PendPin.PathMa}
    {pw : Std.Usize → BeamcProofs.CertCheck.PendPin.PathRets} {W : SegCalls}
    {σs σs' : State World} {σt σt' : BeamcProofs.Sim.MachEv.State World} {pi ci : Std.Usize}
    {ar0 : BeamcCore.Opt.ssa_sym.sym.Arena} {w0 : Std.U64}
    {y : BeamcProofs.RouteB.Checker.Walk.WState} {psT ps' : certcheck_mach.path_check.P}
    {lits : certcheck_word.Lits} {i : Nat}
    {ar ar2 : BeamcCore.Opt.ssa_sym.sym.Arena} {st st2 : certcheck_mach.MState}
    {cur cur2 : certcheck_mach.Cursor} {step op imm args} (gcG : GcGrows)
    (ht : TgtAt X pi ci ar0 w0 i y psT lits) (hpc : pi.val < X.cert.cut.paths.val.length)
    (hsg : ci.val < X.segs.val.length)
    (hb : InvBody X entryCsr pin c cm ma pw W σs σt pi ci ar0 w0 y psT)
    (hi : BeamcProofs.RouteB.Checker.Walk.Iter X.segs.val[ci.val]
      (alloc.vec.Vec.deref X.cert.cut.paths.val[pi.val].g_arms) y (ar, st, cur, .Barrier step op imm args, false))
    (hte : certcheck_mach.path_check.tgt_event ar X.segs.val[ci.val] st psT cur (.Barrier step op imm args) =
      ok ((opt_verify.VALID, none), ar2, st2, ps', cur2)) (fa : Facts ar2)
    (sia : BeamcProofs.CertCheck.Walk.InArena (ar2, st2))
    (nnv : BeamcProofs.CertCheck.Extend.NoNewVal (wArena y.1) (wArena ar))
    (nnv2 : BeamcProofs.CertCheck.Extend.NoNewVal (wArena ar) (wArena ar2))
    (tgt : BarTgt (ValOf X c σs (BeamcProofs.Sim.MachEv.heapView X.arch X.prog σt) pi ci ar0 w0 (pw pi ar0 w0) y psT)
      X entryCsr entryCsr' pin W ci (cm pi ar0 w0) (ma pi ar0 w0) σt σt' X.segs.val[ci.val] y
      (ar2, st2, cur2, certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true) ar st cur step psT ps')
    (src : ∀ Zn vn npin fz mv, CohAtP (CutEnvV X entryCsr pin (ma pi ar0 w0) Zn npin y psT) Zn
        (Reads.ofState (seen X W ci σt y).m)
        (BeamcProofs.Sim.MachEv.heapView X.arch X.prog σt) (cm pi ar0 w0) (ma pi ar0 w0) vn npin psT.lits (y.1, y.2.1) →
      AliveIn y.1 psT y.2.1.epoch → BeamcProofs.CertCheck.PendPin.PendPinned (pw pi ar0 w0).word y.1 psT npin →
      SrcPart X c σs pi ci ar0 w0 psT vn (pw pi ar0 w0) y.2.1.epoch.val
        (LeftWord (BeamcProofs.Sim.MachEv.heapView X.arch X.prog σt) npin) →
      SrcPart X c σs' pi ci ar0 w0 ps' (excVn psT ps' npin vn) (pw pi ar0 w0) st2.epoch.val
          (LeftWord (BeamcProofs.Sim.MachEv.heapView X.arch X.prog σt')
            (barPin ps' npin fz st2 (Reads.ofState (seen X W ci σt'
              (ar2, st2, cur2, certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true)).m) mv)) ∨
        SrcOff X pi ci ar0 w0 ps' st2.epoch.val
          (barPin ps' npin fz st2 (Reads.ofState (seen X W ci σt'
            (ar2, st2, cur2, certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true)).m) mv))
    (mc : MovedCross X entryCsr entryCsr' pin c cm ma pw W σs σt σt' pi ci ar0 w0 y
      (ar2, st2, cur2, certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true) psT ps')
    (pf : PendFree ps' ps'.lits (ar2, st2)) (al : AliveIn ar2 ps' st2.epoch)
    (hctx : σt'.proc.ctxAddr = σt.proc.ctxAddr) (sm : SlotMem (cm pi ar0 w0) st2 σt')
    (tpc : TgtPc X W pin ci σt' (ar2, st2, cur2, certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true)) :
    InvBody X entryCsr' pin c cm ma pw W σs' σt' pi ci ar0 w0
      (ar2, st2, cur2, certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true) ps' := by
  obtain ⟨Zn, vn, npin, hco, hzi, ⟨hpx, vnl, -, nf, mvi⟩, hpp, ⟨hpf, hal⟩, hsrc, -⟩ := hb
  -- a path whose source is elsewhere has a branch to take first
  replace hsrc := srcPart_of_stop (Reads.ofState (seen X W ci σt y).m) ht hpc hsg hi
    (.inr (.inr ⟨_, _, _, _, rfl⟩)) hsrc
  have gEv : BeamcProofs.CertCheck.Walk.Grow (ar, st) (ar2, st2) :=
    tgt_event_grow (fun _ _ _ _ _ _ _ _ _ _ h => finishBarrier_grow bgc h) hte
  have faR : Facts ar := BeamcProofs.CertCheck.Walk.facts_back' (a := (ar, st)) (b := (ar2, st2)) gEv fa
  have pre : y.1.nodes.val <+: ar.nodes.val :=
    rtg_grow (Reads.ofState (seen X W ci σt y).m) gcG
      (b := ((ar, st, cur, certcheck_mach.Ev.Barrier step op imm args, false), psT))
      (Relation.ReflTransGen.single (.iter (ps := psT) hi)) (.inr fun _ h => by cases h)
  have coh' := stop_coh (BeamcProofs.CertCheck.Walk.frameStable_walkEnvS _ _ _ _ _ _ _ _ _) hi faR nnv hco
  obtain ⟨Zn', fz, mv, prem, hzi', nf2⟩ := tgt Zn vn npin (valOf_of hsrc hpp vnl nf) coh' hzi
  exact invBody_event_barrier_c bgc hte (BeamcProofs.CertCheck.Walk.frameStable_walkEnvS _ _ _ _ _ _ _ _ _)
    (cohAtP_excVn coh' (BeamcProofs.CertCheck.CallMove.pendFree_stop (Reads.ofState (seen X W ci σt y).m) hi hco.1 hpf))
    fa sia nnv2 fz prem (hpp.keep pre fun _ _ => rfl)
    (npin' := barPin ps' npin fz st2 (Reads.ofState (seen X W ci σt' (ar2, st2, cur2, certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true)).m) mv)
    (fun x hx => by unfold barPin; rw [if_pos hx])
    (fun x hx hr => by unfold barPin; rw [if_neg hx, dif_neg hr])
    (barPin_forced sia) (src Zn vn npin fz mv hco hal hpp hsrc)
    (fun hco' => (mc Zn vn npin _ Zn' _ (valOf_of hsrc hpp vnl nf) hco hzi mvi hco' fun r x h => by
      by_cases hp : Pend ps' x
      · have hps := BeamcProofs.CertCheck.EventBarrier.tgtEvent_barrier_ps hte
        obtain ⟨_, w, -, -, hw⟩ := hpp x (BeamcProofs.CertCheck.PendPin.Pend.of_push hps.1 hps.2 hp)
        exact ⟨w, by unfold barPin; rw [if_pos hp, hw]; rfl⟩
      · exact ⟨_, by unfold barPin; rw [if_neg hp, dif_pos ⟨r, h⟩]⟩).of_le fun _ _ h => excVn_some h) pf al hzi'
    (hpx.trans hctx.symm) (vnLane_excVn vnl) sm nf2 tpc
    ((BeamcProofs.CertCheck.MovedRec.run_later (Reads.ofState σt.m)
      (Relation.ReflTransGen.single (.iter (ps := psT) hi)) (.inr fun _ h => by cases h)).2
      (BeamcProofs.CertCheck.MovedRec.tgtAt_upTo (Reads.ofState σt.m) ht
        (BeamcProofs.RouteB.Checker.Walk.iter_running hi))).1

/-! ## Every event -/

/-- What a branch event is given (`invBody_branch`'s premises). -/
structure BranchPrem (X : CutCtx World) (entryCsr : Nat → BitVec 64) (pin : EntryPin) (c : Nat)
    (cm : Nat → Nat → Option BeamcProofs.Sim.Memory) (ma : Nat → Option BeamcProofs.Sim.Memory)
    (pw : BeamcProofs.CertCheck.PendPin.Rets) (W : SegCalls) (pi ci : Std.Usize)
    (ar0 : BeamcCore.Opt.ssa_sym.sym.Arena) (w0 : Std.U64) (σs σs' : State World)
    (σt σt' : BeamcProofs.Sim.MachEv.State World) (s : opt_verify.seg.Segment) (choices : Slice Std.U32)
    (y y' : BeamcProofs.RouteB.Checker.Walk.WState) (psT : certcheck_mach.path_check.P) (cc : Std.U32)
    (taken : Bool) : Prop where
  src : σs' = σs
  arm : BeamcProofs.CertCheck.CutChecked.ArmTaken X entryCsr pin σt s choices y
  cnd : ∀ stp cond th el, s.steps.val[y.2.2.1.step.val]? = some stp → stp.kind = .Branch cond th el →
    BeamcProofs.CertCheck.EvalStable.MachTree (wArena y.1) cond.val ∧
      isFlagsLeaf ((wArena y.1)[cond.val]?) = false
  nnv : BeamcProofs.CertCheck.Extend.NoNewVal (wArena y.1) (wArena y'.1)
  facts : BranchFactsAt X entryCsr pin c W cm ma pw pi ci ar0 w0 σs σt y psT cc taken y'.2.1
  hop : BranchHop X W pin ci σt σt' y y'

/-- What every event that opens an epoch is given on the target's side, besides its valuation. -/
structure OpenPrem (X : CutCtx World) (W : SegCalls) (pin : EntryPin) (ci : Std.Usize)
    (σt σt' : BeamcProofs.Sim.MachEv.State World) (y' : BeamcProofs.RouteB.Checker.Walk.WState)
    (ps' : certcheck_mach.path_check.P) : Prop where
  pf : PendFree ps' ps'.lits (y'.1, y'.2.1)
  al : AliveIn y'.1 ps' y'.2.1.epoch
  ctxAddr : σt'.proc.ctxAddr = σt.proc.ctxAddr
  tgt : TgtPc X W pin ci σt' y'

/-- **A barrier and a `Gc` event open a slot**: each raises the epoch. -/
theorem event_opens (R : Reads) {s : opt_verify.seg.Segment} {choices : Slice Std.U32}
    {y : BeamcProofs.RouteB.Checker.Walk.WState} {ar ar2 : BeamcCore.Opt.ssa_sym.sym.Arena}
    {st st2 : certcheck_mach.MState} {psT ps' : certcheck_mach.path_check.P} {cur cur2 : certcheck_mach.Cursor}
    {ev : certcheck_mach.Ev} (hi : BeamcProofs.RouteB.Checker.Walk.Iter s choices y (ar, st, cur, ev, false))
    (hte : certcheck_mach.path_check.tgt_event ar s st psT cur ev =
      ok ((opt_verify.VALID, none), ar2, st2, ps', cur2))
    (h : (∃ a o im xs, ev = .Barrier a o im xs) ∨ ∃ k, ev = .Gc k) : slotOf st2 ≠ slotOf y.2.1 := by
  intro same
  obtain ⟨s1, stop⟩ := BeamcProofs.CertCheck.SlotRun.iter_slot_of R hi fun _ =>
    BeamcProofs.CertCheck.SlotRun.event_nobad hi hte
  obtain ⟨_, -, -, gcep⟩ := stop rfl
  have epz : st2.epoch.val = y.2.1.epoch.val := congrArg Prod.fst same
  have le1 : y.2.1.epoch.val ≤ st.epoch.val := by
    rcases s1 with ⟨e, -⟩ | l
    · exact Nat.le_of_eq e.symm
    · exact Nat.le_of_lt l
  rcases h with ⟨_, _, _, _, rfl⟩ | ⟨k, rfl⟩
  · have := BeamcProofs.CertCheck.SlotRun.event_barrier_epoch R hte
    omega
  · have l1 : y.2.1.epoch.val < st.epoch.val := gcep rfl k rfl
    have e2 : st2 = st := BeamcProofs.CertCheck.SlotRun.event_state hte (by simp)
    rw [e2] at epz
    omega

/-- **`StepSrc.event`** for one accepted path: whatever event restarts the walk, `InvBody` holds after it.
The premises are asked only of the event that happened. -/
theorem invBody_event (gcG : GcGrows) (bgc : BarrierGcGrowsP) {X : CutCtx World}
    {entryCsr entryCsr' : Nat → BitVec 64} {pin : EntryPin}
    {c : Nat} {cm : Std.Usize → BeamcProofs.CertCheck.PendPin.PathCm}
    {ma : Std.Usize → BeamcProofs.CertCheck.PendPin.PathMa}
    {pw : Std.Usize → BeamcProofs.CertCheck.PendPin.PathRets} {W : SegCalls}
    {σs σs' : State World} {σt σt' : BeamcProofs.Sim.MachEv.State World} {pi ci : Std.Usize}
    {ar0 : BeamcCore.Opt.ssa_sym.sym.Arena} {w0 : Std.U64} (hA : Accepted X pi ci ar0 w0) {i : Nat}
    {y : BeamcProofs.RouteB.Checker.Walk.WState} {psT : certcheck_mach.path_check.P}
    {lits : certcheck_word.Lits} (ht : TgtAt X pi ci ar0 w0 i y psT lits)
    (hpc : pi.val < X.cert.cut.paths.val.length) (hsg : ci.val < X.segs.val.length)
    {ar ar2 : BeamcCore.Opt.ssa_sym.sym.Arena} {st st2 : certcheck_mach.MState}
    {cur cur2 : certcheck_mach.Cursor} {ps' : certcheck_mach.path_check.P} {ev : certcheck_mach.Ev}
    (hb : InvBody X entryCsr pin c cm ma pw W σs σt pi ci ar0 w0 y psT)
    (hi : BeamcProofs.RouteB.Checker.Walk.Iter X.segs.val[ci.val]
      (alloc.vec.Vec.deref X.cert.cut.paths.val[pi.val].g_arms) y (ar, st, cur, ev, false))
    (hte : certcheck_mach.path_check.tgt_event ar X.segs.val[ci.val] st psT cur ev =
      ok ((opt_verify.VALID, none), ar2, st2, ps', cur2)) (fa : Facts ar2)
    (nobad : ∀ k, ev ≠ .Bad k) (nofail : ∀ a b d, ev ≠ .Fails a b d)
    -- the function's and the linked program's static facts
    (lk : X.LinkOk) (lf : X.LitFacts)
    (termL : ∀ w v, BeamcProofs.Sim.LaneRepr (BeamcProofs.Sim.MachEv.heapView X.arch X.prog σt) .Term w v →
      valLane v = .Term)
    -- the prophecy `cm`, right at a slot the event opens
    (opens : slotOf st2 ≠ slotOf y.2.1 → SlotMem (cm pi ar0 w0) st2 σt')
    -- the event's own premises
    (br : ∀ a cc t, ev = .Branch a cc t → entryCsr' = entryCsr ∧ BranchPrem X entryCsr pin c (cm pi ar0 w0)
      (ma pi ar0 w0) (pw pi ar0 w0) W
        pi ci ar0 w0
      σs σs' σt σt' X.segs.val[ci.val] (alloc.vec.Vec.deref X.cert.cut.paths.val[pi.val].g_arms) y
      (ar2, st2, cur2, certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true) psT cc t)
    (op : (∀ a cc t, ev ≠ .Branch a cc t) → OpenPrem X W pin ci σt σt'
      (ar2, st2, cur2, certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true) ps')
    (mv : (∀ a cc t, ev ≠ .Branch a cc t) → MovedCross X entryCsr entryCsr' pin c cm ma pw W σs σt σt' pi ci ar0 w0 y
      (ar2, st2, cur2, certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true) psT ps')
    (gc : ∀ k, ev = .Gc k → σs' = σs ∧ GcTgt (ValOf X c σs (BeamcProofs.Sim.MachEv.heapView X.arch X.prog σt) pi ci ar0 w0 (pw pi ar0 w0) y psT)
      X entryCsr entryCsr' pin W ci (cm pi ar0 w0) (ma pi ar0 w0) σt σt' y
      (ar2, st2, cur2, certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true) psT ps')
    (bar : ∀ step o imm args, ev = .Barrier step o imm args →
      BeamcProofs.CertCheck.Walk.InArena (ar2, st2) ∧
      BeamcProofs.CertCheck.Extend.NoNewVal (wArena y.1) (wArena ar) ∧
      BeamcProofs.CertCheck.Extend.NoNewVal (wArena ar) (wArena ar2) ∧
      BarTgt (ValOf X c σs (BeamcProofs.Sim.MachEv.heapView X.arch X.prog σt) pi ci ar0 w0 (pw pi ar0 w0) y psT)
        X entryCsr entryCsr' pin W ci (cm pi ar0 w0) (ma pi ar0 w0) σt σt' X.segs.val[ci.val] y
        (ar2, st2, cur2, certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true) ar st cur step psT ps' ∧
      ∀ Zn vn npin fz mv, CohAtP (CutEnvV X entryCsr pin (ma pi ar0 w0) Zn npin y psT) Zn
          (Reads.ofState (seen X W ci σt y).m)
          (BeamcProofs.Sim.MachEv.heapView X.arch X.prog σt) (cm pi ar0 w0) (ma pi ar0 w0) vn npin psT.lits
              (y.1, y.2.1) →
        AliveIn y.1 psT y.2.1.epoch → BeamcProofs.CertCheck.PendPin.PendPinned (pw pi ar0 w0).word y.1 psT npin →
        SrcPart X c σs pi ci ar0 w0 psT vn (pw pi ar0 w0) y.2.1.epoch.val
          (LeftWord (BeamcProofs.Sim.MachEv.heapView X.arch X.prog σt) npin) →
        SrcPart X c σs' pi ci ar0 w0 ps' (excVn psT ps' npin vn) (pw pi ar0 w0) st2.epoch.val
            (LeftWord (BeamcProofs.Sim.MachEv.heapView X.arch X.prog σt')
              (barPin ps' npin fz st2 (Reads.ofState (seen X W ci σt'
                (ar2, st2, cur2, certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true)).m) mv)) ∨
          SrcOff X pi ci ar0 w0 ps' st2.epoch.val
            (barPin ps' npin fz st2 (Reads.ofState (seen X W ci σt'
              (ar2, st2, cur2, certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true)).m) mv)) :
    InvBody X entryCsr' pin c cm ma pw W σs' σt' pi ci ar0 w0
      (ar2, st2, cur2, certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true) ps' := by
  have R0 : Reads := Reads.ofState σt.m
  rcases event_cases hte nobad nofail with ⟨a, o, im, xs, rfl⟩ | ⟨k, rfl⟩ | ⟨a, cc, t, rfl⟩
  · have sm := opens (event_opens R0 hi hte (.inl ⟨_, _, _, _, rfl⟩))
    obtain ⟨sia, nnv, nnv2, tgt, src⟩ := bar a o im xs rfl
    obtain ⟨pf, al, hctx, tpc⟩ := op (by simp)
    exact invBody_event_barrier bgc gcG ht hpc hsg hb hi hte fa sia nnv nnv2 tgt src (mv (by simp)) pf al hctx sm tpc
  · have sm := opens (event_opens R0 hi hte (.inr ⟨_, rfl⟩))
    obtain ⟨rfl, tgt⟩ := gc k rfl
    obtain ⟨pf, al, hctx, tpc⟩ := op (by simp)
    have g := BeamcProofs.CertCheck.Walk.grow_trans
      (BeamcProofs.CertCheck.CutWalk.walkRun_grow (Reads.ofState (seen X W ci σt y).m) gcG (barGrows gcG)
        ((WalkRun.refl (ps0 := psT)).iter hi) (.inr fun _ h => by cases h))
      (tgt_event_grow (barGrows gcG) hte)
    exact invBody_event_gc gcG hA ht hpc hsg hb hi hte (BeamcProofs.CertCheck.Walk.facts_back' g fa) lk lf
      termL tgt (mv (by simp)) pf al hctx sm tpc
  · obtain ⟨rfl, rfl, arm, cnd, nnv, facts, hop⟩ := br a cc t rfl
    have sm : SlotMem (cm pi ar0 w0) st2 σt' := by
      by_cases e : slotOf st2 = slotOf y.2.1
      · obtain ⟨_, _, _, -, -, ⟨-, -, sm, -⟩, -⟩ := id hb
        have h : (seen X W ci σt' (ar2, st2, cur2, certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true)).m.mem
            = σt.m.mem := congrArg Reads.mem hop.reads
        rw [BeamcProofs.CertCheck.SlotRun.seen_mem] at h
        exact sm.same e h
      · exact opens e
    exact invBody_branch gcG ht hpc hsg hb hi hte fa arm cnd nnv facts hop sm

end BeamcProofs.CertCheck.CutWalk
