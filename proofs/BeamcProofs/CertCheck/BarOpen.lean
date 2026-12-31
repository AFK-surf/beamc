import BeamcProofs.CertCheck.EventStep
import BeamcProofs.CertCheck.BarTerms
import BeamcProofs.CertCheck.MemAtProphecy

/-! # The epoch a barrier opens (LV, VIEWMEM-WALK; BAR-TGT's `P'`)

`BarSite.move` asks for the walk's predicate `P'` (`CutEnvV`) at the environment after the call: the new view,
epoch, entry words and live set. `cutEnvV_opens` gives it where the machine stands after the call:

* the activation's words are the old ones (`WalkEnv` reads neither the view, nor the epoch, nor the live set);
* `ViewMem` (VIEWMEM-WALK): the epoch's memory is the machine's (`MemAtProphecy.memAtOf_open`), whose words are
  what its heap view reads (`OffInMem`: `heapView_in_mem`);
* the view's facts `ViewFacts` (`viewFacts_barrier`): a term of the state after the call is an old one a root
  keeps, so the leaf of a `Term`-typed value (`ApplyGc.RootHeld`), or a result the barrier added
  (`BarTerms.barTerms_at`): such a leaf again, or a new `Fresh` node, pinned to the word its register holds. -/

open Aeneas Aeneas.Std Result

namespace BeamcProofs.CertCheck.BarOpen

open BeamcCore.CertCheck
open BeamcProofs.SsaSym.W
open BeamcProofs.CertCheck.Coh
open BeamcProofs.CertCheck.CutWalk
open BeamcProofs.CertCheck.FinishBarrierRun
open BeamcProofs.CertCheck.ApplyGcSpec
open BeamcProofs.CertCheck.BarTerms (TermLeaf)
open BeamcProofs.CertCheck.PendPin
open BeamcProofs.RouteB.Checker.MachInv
open BeamcProofs.CertCheck.SegStep (wArena_plain)

variable {World : Type}

/-- **The walk's environment where a call opens an epoch** (VIEWMEM-WALK). `entryCsr'`: the entry words of the
new epoch, any (a collection may move them; the old ones are not read). `gcs`: the record starts
the new epoch afresh, as every barrier does (`tgt_event_gcs`). -/
theorem cutEnvV_opens {X : CutCtx World} {entryCsr entryCsr' : Nat → BitVec 64} {pin : EntryPin}
    {ma : BeamcProofs.SsaSym.W.Openings} {Zn Zn' : BeamcProofs.CertCheck.Region.Zones}
    {npin npin' : Nat → Option (BitVec 64)} {y y' : BeamcProofs.RouteB.Checker.Walk.WState}
    {psT ps' : certcheck_mach.path_check.P} {E : WEnv} (hE : CutEnvV X entryCsr pin ma Zn npin y psT E)
    {σt' : BeamcProofs.Sim.MachEv.State World} {view' : BeamcProofs.Sim.HeapView} {live' : Nat → Prop}
    (vle : view'.Le (BeamcProofs.Sim.MachEv.heapView X.arch X.prog σt'))
    (off : BeamcProofs.Sim.MachEv.OffInMem X.prog σt') (memOpen : ma.Opens y'.2.1.epoch.val σt'.m.mem view')
    (sees : view'.Sees X.prog.literals)
    (live : ∀ u, BeamcProofs.CertCheck.Walk.AliveVal y'.1 ps' y'.2.1.epoch u → live' u)
    (known : ViewFacts X.f Zn' npin' y'.1 y'.2.1 view') (gcs : y'.2.1.epoch ∈ ps'.gc_epochs.val) :
    CutEnvV X entryCsr' pin ma Zn' npin' y' ps'
      { E with view := view', epoch := y'.2.1.epoch.val, csr := fun k => some (entryCsr' k), live := live' } := by
  obtain ⟨⟨⟨-, hsp, hctx⟩, hY⟩, hep⟩ := hE
  refine ⟨⟨⟨rfl, hsp, hctx⟩, hY⟩, rfl, hep.mem, ⟨σt'.m.mem, ?_, fun a x hx => ?_⟩, sees, live, known,
    .gc gcs ⟨memOpen.2, σt'.m.mem, memOpen.1, fun a x hx =>
      BeamcProofs.RouteB.Cut.Word.heapView_in_mem off a x (vle.1 a x hx)⟩⟩
  · show E.memAt y'.2.1.epoch.val = _
    rw [hep.mem]; exact memOpen.1
  · exact BeamcProofs.RouteB.Cut.Word.heapView_in_mem off a x (vle.1 a x hx)

/-- A `WordNode` is no value leaf of the word arena. -/
theorem word_not_val {ar : Arena} {x : Nat} {u : U32} (hn : WordNode ar x) : (wArena ar)[x]? ≠ some (.Val u) := by
  rcases hn with ⟨k, hn⟩ | ⟨a, e, hn⟩
  · rw [wArena_plain hn (by simp [decodeLeaf])]
    simp [ofExtracted]
  · rw [wArena_plain hn (by simp [decodeLeaf])]
    simp [ofExtracted]

/-- **`ViewFacts` after a collecting barrier**: over the run of `finish_barrier` (`run`) and of its collection
(`out`), from the facts before the call (`hk`). `newT`: `BarTerms.barTerms_at`. `zone`: the new heap zone has
every word the new view reads (`ZonesIn.ZonesAt`). `retT`: an unpaired result is a term's word, at its pin. -/
theorem viewFacts_barrier {f : BeamcCore.Opt.ssa.SsaFunction} {Zn Zn' : BeamcProofs.CertCheck.Region.Zones}
    {npin npin' : Nat → Option (BitVec 64)} {R : Reads} {lits : certcheck_word.Lits}
    {s : opt_verify.seg.Segment} {ar arR ar2 : Arena} {st st2 : MState} {step : U32} {res terms : Slice U32}
    {stp : opt_verify.seg.SymStep} {ws : alloc.vec.Vec SegWrite} {c : alloc.vec.Vec (U32 × U8 × U32)}
    {arA arB : Arena} {stA stN st3 stB : MState} {v : alloc.vec.Vec U32}
    {roots sv : Slice opt_verify.seg.Loc} {view view' : BeamcProofs.Sim.HeapView}
    (hk : ViewFacts f Zn npin ar st view) (pre0 : ar.nodes.val <+: arR.nodes.val)
    (run : FinishRun s arR st step res terms ar2 st2 stp ws c arA stA stN v st3)
    (out : BoundaryOut R lits arR st roots sv true c true arB stB arA stA)
    (newT : ∀ t ∈ terms.val, t ∈ res.val ∧ ((∃ k, arR.nodes.val[t.val]? = some (.Fresh k)) ∨ TermLeaf f arR t))
    (zone : ∀ a x, view'.stable a = some x → Zn'.heap a 8)
    (retT : ∀ t ∈ terms.val, (∃ k, arR.nodes.val[t.val]? = some (.Fresh k)) →
      ∃ w x, npin' t.val = some w ∧ BeamcProofs.Sim.LaneRepr view' .Term w x ∧
        BeamcProofs.CertCheck.FactDefs.ObjFacts st2 t x)
    (hcolB : ∃ op imm args roots, stp.kind = .Barrier op imm args roots ∧
      certcheck_mach.barrier_collects op = ok true)
    (movedTerm : ∀ t ∈ st2.terms.val,
      (∃ ep' w tag sz, ep'.val = stB.epoch.val + 1 ∧ (ep', w, t) ∈ stA.moved.val ∧
        ∃ known, certcheck_mach.known_terms arR st = ok known ∧ (w, tag, sz) ∈ known.val) →
      WordNode ar2 t.val ∧
        (∃ w x, npin' t.val = some w ∧ BeamcProofs.Sim.LaneRepr view' .Term w x ∧
            BeamcProofs.CertCheck.FactDefs.ObjFacts st2 t x)) :
    ViewFacts f Zn' npin' ar2 st2 view' := by
  obtain ⟨-, -, hst2, hvt, wi, ⟨v1, -, est'⟩, -⟩ := run
  obtain ⟨vv, T, G, Z, Mv, Pa, C, hstA, -, ch, -, -, -, g12, -, -, -, hT, -⟩ := out
  obtain ⟨Tnk, -, hTnk, hne⟩ := hst2
  obtain ⟨op', imm', args', roots', hk', hc'⟩ := hcolB
  have hTnkEq : Tnk = stA.terms := hTnk op' imm' args' roots' hk' hc'
  obtain ⟨ie, ve, -, -, est2⟩ := FinishBarrier.new_epoch_eq hne
  obtain ⟨fg2, est3, -⟩ := wi
  have pRB : arR.nodes.val <+: arB.nodes.val := ch.1.1.1
  have pBA : arB.nodes.val <+: arA.nodes.val := g12.1
  have pA2 : arA.nodes.val <+: ar2.nodes.val := fg2.1
  have pR2 := (pRB.trans pBA).trans pA2
  have hB : stB.terms = st.terms := ch.1.2.2.2.2.2.2.2.1
  have hterms : st2.terms = v := by rw [est', est3]
  have hN : stN.terms = T := by rw [est2, hTnkEq, hstA]
  refine ⟨zone, fun t ht => ?_⟩
  rw [hterms, hvt, hN] at ht
  rcases List.mem_append.mp ht with ht | ht
  · rcases hT t ht with ⟨hm, ⟨u, hu⟩, -⟩ | hmv
    · rw [hB] at hm
      rcases hk.2 t hm with h | ⟨hf, -⟩
      · exact .inl (TermLeaf.mono (pre0.trans pR2) h)
      · exact absurd hu (word_not_val (hf.mono ((pre0.trans pRB).trans pBA)))
    · refine .inr (movedTerm t (by rw [hterms, hvt, hN]; exact List.mem_append_left _ ht) ?_)
      obtain ⟨ep', w, tag, sz, hep', hm, hkn⟩ := hmv
      exact ⟨ep', w, tag, sz, hep', by rw [hstA]; exact hm, hkn⟩
  · rcases (newT t ht).2 with ⟨k, hf⟩ | h
    · exact .inr ⟨.inl ⟨k, BeamcProofs.CertCheck.AddSound.prefix_getElem? pR2 hf⟩, retT t ht ⟨k, hf⟩⟩
    · exact .inl (TermLeaf.mono pR2 h)

/-- **An unpaired result's pin is the word its register holds** (`barPin`): `viewFacts_barrier`'s `retT`, when
the word each register returned for it represents a term (`retTerm`, from the call's row). The barrier made its node, so
the facts from before it (`kept`), which name nodes the walk had (`nf`), are none of it. -/
theorem retT_barPin {ps' : certcheck_mach.path_check.P} {npin fz : Nat → Option (BitVec 64)}
    {mv : Nat → Option (BitVec 64)}
    {arR ar2 : Arena} {st2 : MState} {R' : Reads} {terms : Slice U32} {view' : BeamcProofs.Sim.HeapView}
    (pR2 : arR.nodes.val <+: ar2.nodes.val)
    (held : ∀ t ∈ terms.val, (∃ k, arR.nodes.val[t.val]? = some (.Fresh k)) → ∃ e ∈ st2.regs.val, e.2 = t)
    (pendV : ∀ x, Pend ps' x → ∃ k, ar2.nodes.val[x]? = some (.Val k))
    (retTerm : ∀ (r : Nat) (t : U32), t ∈ terms.val → (∃ k, arR.nodes.val[t.val]? = some (.Fresh k)) →
      RegHolds st2 r t.val → ∃ x, BeamcProofs.Sim.LaneRepr view' .Term (R'.reg r) x)
    (noFact : ∀ t ∈ terms.val, (∃ k, arR.nodes.val[t.val]? = some (.Fresh k)) →
      (∀ e ∈ st2.tags.val, e.1 ≠ t) ∧ (∀ e ∈ st2.sizes.val, e.1 ≠ t)) :
    ∀ t ∈ terms.val, (∃ k, arR.nodes.val[t.val]? = some (.Fresh k)) →
      ∃ w x, barPin ps' npin fz st2 R' mv t.val = some w ∧ BeamcProofs.Sim.LaneRepr view' .Term w x ∧
        BeamcProofs.CertCheck.FactDefs.ObjFacts st2 t x := by
  intro t ht hf
  obtain ⟨e, he, rfl⟩ := held t ht hf
  have hr : ∃ r, RegHolds st2 r e.2.val := ⟨e.1.val, e, he, rfl, rfl⟩
  have np : ¬ Pend ps' e.2.val := fun p => by
    obtain ⟨k, hk⟩ := pendV _ p
    obtain ⟨k', hk'⟩ := hf
    have := BeamcProofs.CertCheck.AddSound.prefix_getElem? pR2 hk'
    rw [hk] at this
    cases this
  obtain ⟨x, hx⟩ := retTerm (Classical.choose hr) e.2 ht hf (Classical.choose_spec hr)
  refine ⟨_, x, by unfold barPin; rw [if_neg np, dif_pos hr], hx,
    ⟨fun f hf' h => absurd h ((noFact e.2 ht hf).1 f hf'),
     fun f hf' h => absurd h ((noFact e.2 ht hf).2 f hf')⟩⟩

end BeamcProofs.CertCheck.BarOpen
