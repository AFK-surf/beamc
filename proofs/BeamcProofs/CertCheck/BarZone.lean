import BeamcProofs.CertCheck.GcMachBarrier
import BeamcProofs.CertCheck.SegprodGcSite
import BeamcProofs.CertCheck.TagsWalk

/-!
# The zone clause of a collecting barrier's site (BAR-RES-REPR (3); LV)

`BarSite.move` asks that every term word of the state after the barrier lies in the new heap zone, at `barW`: a
`Term`-lane result's is the word the call returned, any other node's the collection's (`relocW`).
`SegprodGcSite.HeapZone` says it at `relocW`, for the value nodes. `zone_of_heapZone` closes the difference:

* a term word has a tag fact (`TermWord`), and the tag facts after the barrier are among those before it, which
  name nodes the arena had (`TagsWalk`). So its node is no `Fresh` result of the call;
* it is then a value node: a term a root held, or a paired result;
* a node with a tag fact is one the boundary's base state names, which a `Term`-lane result is not
  (BAR-RES-NEW, `resNew`). So its word is `relocW`. A returned word is never read through a tag fact.
-/

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.CertCheck.BarZone

open BeamcCore.CertCheck
open BeamcProofs.RouteB.Checker.MachInv
open BeamcProofs.SsaSym.W
open BeamcProofs.CertCheck.Coh
open BeamcProofs.CertCheck.Live
open BeamcProofs.CertCheck.ApplyGcSpec
open BeamcProofs.CertCheck.GcMachProd
open BeamcProofs.CertCheck.GcMachBarrier
open BeamcProofs.CertCheck.FinishBarrierRun
open BeamcProofs.CertCheck.Region (Zones TermWord)
open BeamcProofs.CertCheck.SegStep (wArena_plain)
open BeamcProofs.Ssa (bind_eq_ok)
open BeamcProofs.Opt.Escape (loop_success)

/-- `fact_of` answers `U64::MAX` or the fact of an entry. -/
theorem fact_of_mem {xs : Slice (U32 × U64)} {x : U32} {t : U64} (h : certcheck_mach.fact_of xs x = ok t) :
    t = core.num.U64.MAX ∨ ∃ e ∈ xs.val, e.1 = x := by
  unfold certcheck_mach.fact_of certcheck_mach.fact_of_loop at h
  refine loop_success _ (fun y => y.2 = core.num.U64.MAX ∨ ∃ e ∈ xs.val, e.1 = x)
    (fun y => y = core.num.U64.MAX ∨ ∃ e ∈ xs.val, e.1 = x) ?_ ?_ _ _ (.inl rfl) h
  · rintro ⟨i, o⟩ y' inv step
    unfold certcheck_mach.fact_of_loop.body at step
    try dsimp only at step
    split at step
    · split at step
      · obtain ⟨⟨i2, i3⟩, hx, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨o1, ho, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨i4, -, step⟩ := (bind_eq_ok _ _ _).mp step
        have e := Result.ok_injective step
        simp only [ControlFlow.cont.injEq] at e
        subst e
        obtain ⟨hlt, he⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ hx
        by_cases hi : i2 = x
        · exact .inr ⟨(i2, i3), by rw [he]; exact List.getElem_mem hlt, hi⟩
        · have ho' : (if i2 = x then ok i3 else ok o) = ok o1 := ho
          rw [if_neg hi] at ho'
          cases Result.ok_injective ho'
          exact inv
      · cases Result.ok_injective step
    · cases Result.ok_injective step
  · rintro ⟨i, o⟩ y inv step
    unfold certcheck_mach.fact_of_loop.body at step
    try dsimp only at step
    split at step
    · split at step
      · obtain ⟨⟨i2, i3⟩, -, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨o1, -, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨i4, -, step⟩ := (bind_eq_ok _ _ _).mp step
        cases Result.ok_injective step
      · have e := Result.ok_injective step
        simp only [ControlFlow.done.injEq] at e
        subst e; exact inv
    · have e := Result.ok_injective step
      simp only [ControlFlow.done.injEq] at e
      subst e; exact inv

/-- A term word's base has a tag fact. -/
theorem termWord_tag {b : U32} {k : I64} {w : U8} {st : MState} (h : TermWord b k w st) :
    ∃ e ∈ st.tags.val, e.1 = b := by
  obtain ⟨-, -, tag, htag, hbc⟩ := h
  rcases fact_of_mem htag with e | ⟨e, he, h1⟩
  · subst e
    exfalso
    rcases hbc with hb | hc
    · unfold Region.boxedTest at hb
      rw [if_neg (by decide +kernel)] at hb
      simp at hb
    · unfold Region.consTest at hc
      rw [if_neg (by decide +kernel)] at hc
      simp at hc
  · exact ⟨e, by simpa [BeamcProofs.Ssa.deref_val] using he, h1⟩

/-- **`BarSite.move`'s zone conjunct** from the collection's `HeapZone`. `below`: the tag facts before the
barrier name nodes of the arena before its results (`TagsWalk.tagsBelow_tgtAt`); `newT`: the barrier's term
facts are value nodes or new. -/
theorem zone_of_heapZone {Zn' : Zones} {R R' : Reads} {lits : certcheck_word.Lits}
    {s : opt_verify.seg.Segment} {ar0 ar ar' : Arena} {st st' : MState} {step : U32}
    {results terms : Slice U32} {stp : opt_verify.seg.SymStep} {ws : alloc.vec.Vec SegWrite}
    {c : alloc.vec.Vec (U32 × U8 × U32)} {arA : Arena} {stA : MState} {st2 : MState}
    {v : alloc.vec.Vec U32} {st3 : MState} {roots sv : Slice opt_verify.seg.Loc} {arB : Arena} {stB : MState}
    (run : FinishRun s ar st step results terms ar' st' stp ws c arA stA st2 v st3)
    (out : BoundaryOut R lits ar st roots sv true c true arB stB arA stA)
    (below : TagsWalk.TagsBelow ar0 st)
    (newT : ∀ t ∈ terms.val, (∃ k, ar.nodes.val[t.val]? = some (.Val k)) ∨ ar0.nodes.val.length ≤ t.val)
    {E : WEnv} {ρ : Nat → BitVec 64} {g : BitVec 64 → BitVec 64}
    (resNew : ∀ y ∈ results.val, TermNode (wArena arB) E y.val → ¬ StateNode stB y.val)
    (hz : SegprodGcSite.HeapZone Zn' arB stB st' E ρ g)
    (hcol : ∃ op imm args roots, stp.kind = .Barrier op imm args roots ∧
      certcheck_mach.barrier_collects op = ok true)
    (hMv : ∀ m ∈ stB.moved.val, m.1.val ≤ stB.epoch.val)
    (no : ar'.overflow = false) :
    ∀ b k w, 0 < w.val → TermWord b k w st' → b.val < arB.nodes.val.length →
      (barW (wArena arB) E g ρ R' results st' b.val + k.bv).toNat + w.val ≤ 2 ^ 64 ∧
      Zn'.heap (barW (wArena arB) E g ρ R' results st' b.val + k.bv).toNat w.val := by
  obtain ⟨-, -, hst2, hvt, wi, ⟨v1, -, est'⟩, -⟩ := run
  obtain ⟨fg2, est3, -, -, -⟩ := wi
  obtain ⟨vv, T, G, Z, Mv, Pa, C, hstA, ⟨-, hl2r⟩, ch, -, -, -, g12, -, hreg, hG, hT, -⟩ := out
  obtain ⟨Tnk, -, hTnk, hne2⟩ := hst2
  obtain ⟨opC, immC, argsC, rootsC, hkC, hcC⟩ := hcol
  rw [hTnk opC immC argsC rootsC hkC hcC] at hne2
  obtain ⟨ie, ve, -, -, est2⟩ := FinishBarrier.new_epoch_eq hne2
  have pB : ar.nodes.val <+: arB.nodes.val := ch.1.1.1
  have tagsB : stB.tags = st.tags := TagsWalk.step_tags (a := (ar, st)) (b := (arB, stB)) ch.1
  have tags' : st'.tags = G := by rw [est', est3, est2, hstA]
  have terms' : st'.terms.val = T.val ++ terms.val := by
    rw [est', est3]; show v.val = _; rw [hvt, est2, hstA]
  have moved_ge : ∀ {ep' w0 x : U32}, ep'.val = stB.epoch.val + 1 → (ep', w0, x) ∈ Mv.val →
      arB.nodes.val.length ≤ x.val := by
    intro ep' w0 x hep' hm
    obtain ⟨-, nw, hnw, hall⟩ := hl2r
    have hmnw : (ep', w0, x) ∈ nw := by
      rw [hnw] at hm
      rcases List.mem_append.mp hm with h0 | h1
      · have hle0 : ep'.val ≤ stB.epoch.val := hMv _ h0; omega
      · exact h1
    have noA : arA.overflow = false := by
      cases hA : arA.overflow
      · rfl
      · rw [fg2.2.1 hA] at no; cases no
    rcases hall _ hmnw with ⟨-, hne, j, hj, hj', h2B, h2v, -⟩ | ⟨-, hsq⟩
    · dsimp only at h2B h2v
      rcases (hreg j hj hj').2 with ⟨heq, -⟩ | hf
      · exact absurd (by rw [← h2B, ← heq, h2v]) hne
      · exact h2v ▸ (hf noA).1
    · exact hsq.2.2.2.1 noA
  intro b k w hw tw hb
  obtain ⟨e, he, rfl⟩ := termWord_tag tw
  rw [tags'] at he
  have heB : e ∈ stB.tags.val := by
    rcases hG e he with ⟨heB, _⟩ | ⟨ep', w0, sz, hep', hm, -, -⟩
    · exact heB
    · have := moved_ge hep' hm; omega
  have lt0 : e.1.val < ar0.nodes.val.length := below e (tagsB ▸ heB)
  have sn : StateNode stB e.1.val := .inr (.inr (.inl ⟨e, heB, rfl⟩))
  have hbt : e.1 ∈ st'.terms.val := by
    simpa [BeamcProofs.Ssa.deref_val] using Region.contains_mem tw.1
  have val : ((wArena arB)[e.1.val]?.any isValueNode) = true := by
    rw [terms'] at hbt
    rcases List.mem_append.mp hbt with h | h
    · rcases hT _ h with ⟨-, ⟨u, hu⟩, -⟩ | ⟨ep', w0, tag0, sz0, hep', hm, -⟩
      · rw [← wArena_getElem?_of_lt g12.1 hb, hu]; rfl
      · have := moved_ge hep' hm; omega
    · rcases newT _ h with ⟨u, hu⟩ | h
      · rw [wArena_plain (BeamcProofs.CertCheck.AddSound.prefix_getElem? pB hu) (by simp [decodeLeaf])]
        rfl
      · omega
  have notRes : ¬ ResT (wArena arB) E results st' e.1.val := by
    rintro ⟨tn, ⟨y, hy, hye⟩, -⟩
    exact resNew y hy (hye ▸ tn) (hye ▸ sn)
  have hbw : barW (wArena arB) E g ρ R' results st' e.1.val = relocW (wArena arB) E g ρ e.1.val := if_neg notRes
  rw [hbw]
  exact hz e.1 k w hw tw sn val

end BeamcProofs.CertCheck.BarZone
