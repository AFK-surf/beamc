import BeamcProofs.CertCheck.AliveCollect
import BeamcProofs.CertCheck.BarOpen

/-!
# The walk's environment where a collection opens an epoch (ALIVE-LIVE; B3)

`GcSite.move` and `BarSite.move` ask for the walk's predicate `P'` (`CutEnvV`) at the environment after the
collection, whose live set is `GcMachProd.GcLive` / `GcMachBarrier.BarLive`. `BarOpen.cutEnvV_opens` gives it
from the alive value nodes being live there; here that premise is discharged:

* `cutEnvV_gc`: a collecting `Gc` step (`AliveCollect.aliveVal_gc`);
* `cutEnvV_barrier`: a collecting barrier (`AliveCollect.aliveVal_barrier`).

Both read "the alive nodes were live in the epoch that closes" off the old environment (`EpochEnv.live`), so
the walk carries it from one opening to the next. What is left as premises is the machine's (`vle`, `off`,
`memOpen`, `sees`, `known`, as in `cutEnvV_opens`) and the checker state's (`Slots8`, `slotTree`, `UnbLane`).
`viewFacts_gc` gives `known` at a `Gc` step (at a barrier: `BarOpen.viewFacts_barrier`). The entry words after the
collection are any `csrW`, the sites' own; one `InvBody` still has the same words before and after (RULES: CSR
words per epoch).
-/

open Aeneas Aeneas.Std Result

namespace BeamcProofs.CertCheck.AliveOpen

open BeamcCore.CertCheck
open BeamcProofs.RouteB.Checker.MachInv
open BeamcProofs.SsaSym.W
open BeamcProofs.CertCheck.Coh
open BeamcProofs.CertCheck.CutWalk
open BeamcProofs.CertCheck.ApplyGcSpec
open BeamcProofs.CertCheck.EvalStable (MachTree)
open BeamcProofs.CertCheck.AliveCollect
open BeamcProofs.CertCheck.BarOpen (cutEnvV_opens)
open BeamcProofs.CertCheck.WalkGcStep (Slots8)
open BeamcProofs.CertCheck.GcMachProd (GcLive GcLiveAt)
open BeamcProofs.CertCheck.GcMachBarrier (BarLive)
open BeamcProofs.CertCheck.FinishBarrierRun (FinishRun)
open BeamcProofs.CertCheck.EventBarrier (BarParts)
open BeamcProofs.CertCheck.Walk (AliveVal AliveIn)

variable {World : Type}

/-- `apply_gc`'s last read (the heap register, when the step makes room) keeps the collected state's epoch and
terms, and only adds nodes. -/
theorem gcOut_after {R : Reads} {lits : certcheck_word.Lits} {ar ar1 ar2 arF : Arena} {st st1 st2 stF : MState}
    {roots kept saved : Slice opt_verify.seg.Loc} {room : U32} {en : Bool}
    (out : GcOut R lits ar st roots kept room en saved ar1 st1 ar2 st2 arF stF) :
    stF.epoch = st2.epoch ∧ stF.terms = st2.terms ∧ ar2.nodes.val <+: arF.nodes.val := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hF⟩ := out
  rcases hF with ⟨rfl, rfl⟩ | ⟨-, -, i6, st4, hg, -, rfl⟩
  · exact ⟨rfl, rfl, List.prefix_refl _⟩
  · obtain ⟨w, rfl⟩ := BeamcProofs.CertCheck.PendCollect.regGet_regs hg
    exact ⟨rfl, rfl, (regGet_only hg).1.1⟩

/-- **`ViewFacts` after a collecting `Gc` step**, from the facts before it (`hk`): a term the collection keeps
is a value leaf a root held (`RootHeld`), so the leaf of a `Term`-typed value as before. `zone`: the new heap
zone has every word the new view reads (`ZonesIn.ZonesAt`). -/
theorem viewFacts_gc {f : BeamcCore.Opt.ssa.SsaFunction} {Zn Zn' : BeamcProofs.CertCheck.Region.Zones}
    {npin npin' : Nat → Option (BitVec 64)} {R : Reads} {lits : certcheck_word.Lits}
    {ar ar1 ar2 arF : Arena} {st st1 st2 stF : MState} {roots kept saved : Slice opt_verify.seg.Loc}
    {room : U32} {en : Bool} {view view' : BeamcProofs.Sim.HeapView}
    (hk : ViewFacts f Zn npin ar st view)
    (out : GcOut R lits ar st roots kept room en saved ar1 st1 ar2 st2 arF stF)
    (zone : ∀ a x, view'.stable a = some x → Zn'.heap a 8)
    (movedTerm : ∀ t ∈ stF.terms.val,
      (∃ ep' w tag sz, ep'.val = st1.epoch.val + 1 ∧ (ep', w, t) ∈ st2.moved.val ∧
        ∃ known, certcheck_mach.known_terms ar st = ok known ∧ (w, tag, sz) ∈ known.val) →
      WordNode arF t.val ∧
        (∃ w x, npin' t.val = some w ∧ BeamcProofs.Sim.LaneRepr view' .Term w x ∧
            BeamcProofs.CertCheck.FactDefs.ObjFacts stF t x)) :
    ViewFacts f Zn' npin' arF stF view' := by
  obtain ⟨-, eT, p2F⟩ := gcOut_after out
  obtain ⟨_, _, _, _, _, T, _, _, Mv, _, _, -, -, est2, -, ch, -, -, -, g12, -, -, -, hT, -⟩ := out
  have p02 : ar.nodes.val <+: ar2.nodes.val := ch.1.1.1.trans g12.1
  have hB : st1.terms = st.terms := ch.1.2.2.2.2.2.2.2.1
  refine ⟨zone, fun t ht => ?_⟩
  have ht0 := ht
  rw [eT, est2] at ht
  rcases hT t ht with ⟨hm, ⟨u, hu⟩, -⟩ | hmv
  · rw [hB] at hm
    rcases hk.2 t hm with h | ⟨hf, -⟩
    · exact .inl (BeamcProofs.CertCheck.BarTerms.TermLeaf.mono (p02.trans p2F) h)
    · exact absurd hu (BeamcProofs.CertCheck.BarOpen.word_not_val (hf.mono p02))
  · exact .inr (movedTerm t ht0 (by rw [est2]; exact hmv))

/-- **`CutEnvV` in the epoch a collecting `Gc` step opens**, over the collection's live set `GcLive`, as
`GcSite.move` asks it (the epoch is the collected state's, `st2`): `E` is the environment at `apply_gc`'s base
`(ar1, st1)`, `y` a walk state of the epoch that closes. -/
theorem cutEnvV_gc {X : CutCtx World} {entryCsr csrW : Nat → BitVec 64} {pin : EntryPin}
    {ma : BeamcProofs.SsaSym.W.Openings} {Zn Zn' : BeamcProofs.CertCheck.Region.Zones}
    {npin npin' : Nat → Option (BitVec 64)} {y : BeamcProofs.RouteB.Checker.Walk.WState}
    {ps ps1 : certcheck_mach.path_check.P} {E : WEnv} (hE : CutEnvV X entryCsr pin ma Zn npin y ps E)
    {R : Reads} {ρ : Nat → BitVec 64} {φ : Nat → FlagState} {roots saved : Slice opt_verify.seg.Loc} {en : Bool}
    {lits : certcheck_word.Lits} {s : opt_verify.seg.Segment} {ar ar1 ar2 arF arE : Arena}
    {st st1 st2 stF stE : MState} {kept : Slice opt_verify.seg.Loc} {room : U32}
    {cur cur2 : certcheck_mach.Cursor} {ev : certcheck_mach.Ev} {b : Bool} {k}
    (out : GcOut R lits ar st roots kept room en saved ar1 st1 ar2 st2 arF stF)
    (h : certcheck_mach.path_check.tgt_event arF s stF ps cur (.Gc k) =
      ok ((opt_verify.VALID, none), arE, stE, ps1, cur2))
    (hb : certcheck_mach.path_check.bifcmp_step s k = ok false) (no : arF.overflow = false)
    (s8 : Slots8 roots)
    (slotTree : ∀ ad w, opt_verify.seg.Loc.Mem ad w ∈ roots.val →
      MachTree (wArena ar1) ad.val ∧ isFlagsLeaf ((wArena ar1)[ad.val]?) = false)
    (hc : Coh Zn R ar1 st1 E ρ φ) (nt : UnbLane ar1 st1 E)
    (hep : y.2.1.epoch.val + 1 = stF.epoch.val) (pre : y.1.nodes.val <+: arF.nodes.val)
    (ai : AliveIn y.1 ps y.2.1.epoch)
    {σt' : BeamcProofs.Sim.MachEv.State World} {view' : BeamcProofs.Sim.HeapView}
    (vle : view'.Le (BeamcProofs.Sim.MachEv.heapView X.arch X.prog σt'))
    (off : BeamcProofs.Sim.MachEv.OffInMem X.prog σt') (memOpen : ma.Opens stE.epoch.val σt'.m.mem view')
    (sees : view'.Sees X.prog.literals)
    (known : ViewFacts X.f Zn' npin' arE stE view') :
    CutEnvV X csrW pin ma Zn' npin' (arE, stE, cur2, ev, b) ps1
      { E with view := view', epoch := st2.epoch.val, csr := fun k => some (csrW k),
               live := GcLiveAt en R roots ar1 E ρ } := by
  have e : stE.epoch = st2.epoch := by
    rw [(BeamcProofs.CertCheck.CutWalk.gc_event_same R h).2.1]; exact (gcOut_after out).1
  rw [← e]
  exact cutEnvV_opens (y' := (arE, stE, cur2, ev, b)) hE vle off memOpen sees
    (aliveVal_gc out h hb no s8 slotTree hc nt hep pre ai hE.2.live) known
    (by rw [(BeamcProofs.CertCheck.WalkRecord.tgt_event_gcs h).2.1 _ rfl hb]; simp)

/-- **`CutEnvV` in the epoch a collecting barrier opens**, over its live set `BarLive`: `E` is the environment
at the boundary's base `(arB, stB)`, `(ar, st)` the state at the barrier event, in the epoch of `y`. -/
theorem cutEnvV_barrier {X : CutCtx World} {entryCsr csrW : Nat → BitVec 64} {pin : EntryPin}
    {ma : BeamcProofs.SsaSym.W.Openings} {Zn Zn' : BeamcProofs.CertCheck.Region.Zones}
    {npin npin' : Nat → Option (BitVec 64)} {y : BeamcProofs.RouteB.Checker.Walk.WState}
    {ps ps1 : certcheck_mach.path_check.P} {E : WEnv} (hE : CutEnvV X entryCsr pin ma Zn npin y ps E)
    {R : Reads} {ρ : Nat → BitVec 64} {φ : Nat → FlagState} {roots saved : Slice opt_verify.seg.Loc}
    {lits : certcheck_word.Lits} {s : opt_verify.seg.Segment} {ar ar2 arOut : Arena} {st st1 st2 stOut : MState}
    {cur cur2 cur3 : certcheck_mach.Cursor} {ev : certcheck_mach.Ev} {b : Bool} {step op imm args}
    (h : certcheck_mach.path_check.tgt_event ar s st ps cur (.Barrier step op imm args) =
      ok ((opt_verify.VALID, none), arOut, stOut, ps1, cur2))
    (hcol : certcheck_mach.barrier_collects op = ok true) {vals : alloc.vec.Vec U32} {arR : Arena}
    {res terms : alloc.vec.Vec U32} (bp : BarParts ar s st ps cur step vals arR res terms ar2 st2 cur3)
    {stp : opt_verify.seg.SymStep} {ws : alloc.vec.Vec SegWrite} {c : alloc.vec.Vec (U32 × U8 × U32)}
    {arA : Arena} {stA stN : MState} {v : alloc.vec.Vec U32} {st3 : MState} {arB : Arena} {stB : MState}
    (run : FinishRun s arR st step (alloc.vec.Vec.deref res) (alloc.vec.Vec.deref terms) ar2 st1 stp ws c
      arA stA stN v st3)
    (hcs : ∃ cs, st2 = { st1 with ctx_slots := cs })
    (out : BoundaryOut R lits arR st roots saved true c true arB stB arA stA)
    (no : ar2.overflow = false) (s8 : Slots8 roots)
    (slotTree : ∀ ad w, opt_verify.seg.Loc.Mem ad w ∈ roots.val →
      MachTree (wArena arB) ad.val ∧ isFlagsLeaf ((wArena arB)[ad.val]?) = false)
    (hc : Coh Zn R arB stB E ρ φ) (nt : UnbLane arB stB E)
    (valsVal : ∀ t ∈ vals.val, (∃ k, ar.nodes.val[t.val]? = some (.Val k)) ∨
      ∃ k, ar.nodes.val[t.val]? = some (.Fresh k))
    (resHeld : ∀ y ∈ res.val, ∃ p, BarPlace.Has (wArena arB) st2 p y.val)
    (hep : y.2.1.epoch = st.epoch) (preY : y.1.nodes.val <+: ar.nodes.val)
    (pre : ar.nodes.val <+: ar2.nodes.val) (ai : AliveIn y.1 ps y.2.1.epoch)
    (hval_back : ∀ u, AliveVal arOut ps1 stOut.epoch u → AliveVal ar2 ps1 st2.epoch u)
    {σt' : BeamcProofs.Sim.MachEv.State World} {view' : BeamcProofs.Sim.HeapView}
    (vle : view'.Le (BeamcProofs.Sim.MachEv.heapView X.arch X.prog σt'))
    (off : BeamcProofs.Sim.MachEv.OffInMem X.prog σt') (memOpen : ma.Opens stOut.epoch.val σt'.m.mem view')
    (sees : view'.Sees X.prog.literals)
    (known : ViewFacts X.f Zn' npin' arOut stOut view') :
    CutEnvV X csrW pin ma Zn' npin' (arOut, stOut, cur2, ev, b) ps1
      { E with view := view', epoch := stOut.epoch.val, csr := fun k => some (csrW k),
               live := BarLive R roots (alloc.vec.Vec.deref res) arB st2 E ρ } :=
  cutEnvV_opens (y' := (arOut, stOut, cur2, ev, b)) hE vle off memOpen sees
    (fun u hu => aliveVal_barrier h hcol bp run hcs out no s8 slotTree hc nt valsVal resHeld pre (hep ▸ ai.mono preY)
      (fun u hu => hE.2.live u (by rw [← hep] at hu; exact hu.back ai preY)) u (hval_back u hu)) known
    (by rw [(BeamcProofs.CertCheck.WalkRecord.tgt_event_gcs h).2.2.1 _ _ _ _ rfl]; simp)

end BeamcProofs.CertCheck.AliveOpen
