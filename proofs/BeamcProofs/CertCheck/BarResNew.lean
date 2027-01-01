import BeamcProofs.CertCheck.PendFree
import BeamcProofs.CertCheck.TgtBarrier
import BeamcProofs.CertCheck.GcMachBarrier
import BeamcProofs.CertCheck.ResVal
import BeamcProofs.CertCheck.PairedVal

/-! # BAR-RES-NEW: a barrier's own paired results are new at its boundary (LV)

`GcMachBarrier.gcMach_of_barrier`'s premise `resNew`: a `Term`-lane result of a collecting barrier
is no node of the boundary's base state `(arB, stB)` and no literal reaches it (else its word after
the barrier would be both the relocation of its old word and the returned word).

From `PendFree` at the event's walk state `(ar, st)` (`InvBody`'s conjunct):

* a result that is a value node is one of the paired values `vals` (`tgt_event_loop1` makes the
  others `Fresh`, `TgtBarrier.L1Inv`), taken from this step's `bar_res` entry (`BarParts`);
* this step is not yet among the walk record's barriers (`once`, **BAR-STEP-ONCE**: a walk passes a
  barrier step once, `check_segment`'s forward `next`), so the result is pending (`Pend ps`);
* the cover for `¬ Pend ps` carries from `(ar, st)` over the results' growth (arena only) and
  `gc_boundary`'s loops 0 / 1 to the base (`BoundaryOut`'s cover conjunct), and the literals' reach
  grows with the arena: a state node or a literal reaching the result would reach a pending value.
-/

namespace BeamcProofs.CertCheck.BarResNew

open Aeneas Aeneas.Std Result
open BeamcCore.CertCheck
open BeamcProofs.RouteB.Checker.MachInv
open BeamcProofs.SsaSym.W
open BeamcProofs.CertCheck.Coh
open BeamcProofs.CertCheck.Live
open BeamcProofs.CertCheck.PendPin
open BeamcProofs.CertCheck.SubstState (Below sstep_same)
open BeamcProofs.CertCheck.AddSound (Grows)
open BeamcProofs.CertCheck.BarPlace

/-- **BAR-RES-NEW, the value-node results** (see the module doc). `ar` / `st`: the event's walk
state (`PendFree`); `ar1`: after the results' growth (`tgt_event_loop1`, `l1`); `(arB, stB)`: the
boundary's base, with `BoundaryOut`'s cover conjunct (`base`) and `Facts`. -/
theorem resNew_val {ps : certcheck_mach.path_check.P} {lits : certcheck_word.Lits}
    {ar ar1 arB : Arena} {st stB : MState} {step : U32} {vals res : alloc.vec.Vec U32}
    (pf : PendFree ps lits (ar, st)) (ba : ar.overflow = false → Below (ar, st))
    (hv : vals.val = [] ∨ ∃ e ∈ ps.bar_res.val, e.1 = step ∧ e.2 = vals)
    (l1 : BeamcProofs.CertCheck.TgtBarrier.L1Inv ar vals.val ar1 res.val)
    (once : ∀ b ∈ ps.bars.val, b.step ≠ step)
    (base : ∀ L : Nat → Prop, (ar1.overflow = false → Below (ar1, st)) →
      BeamcProofs.CertCheck.LiveWalk.Cov L ar1 st →
      (arB.overflow = false → Below (arB, stB)) ∧ BeamcProofs.CertCheck.LiveWalk.Cov L arB stB)
    (gB : Grows ar1 arB) (fa : BeamcProofs.CertCheck.Walk.Facts arB) :
    ∀ y ∈ res.val, ((wArena arB)[y.val]?.any isValueNode) = true →
      ¬ StateNode stB y.val ∧ ∀ p ∈ lits.v.val, ¬ Reaches (wArena arB) p.1.val y.val := by
  intro y hy hval
  have gA : Grows ar ar1 := ⟨l1.1, l1.2.1⟩
  obtain ⟨wf, -, no, sm, -⟩ := fa
  have no1 : ar1.overflow = false := BeamcProofs.CertCheck.LiveWalk.ovf_of_grows gB no
  have pend : Pend ps y.val := by
    rcases l1.2.2.2 y hy with hin | hnew
    · rcases hv with h0 | ⟨e, he, hs, rfl⟩
      · rw [h0] at hin; cases hin
      · exact ⟨e, he, fun b hb hbe => once b hb (hbe.trans hs), y, hin, rfl⟩
    · exfalso
      obtain ⟨lo, hi⟩ := hnew no1
      have hn : ar1.nodes.val[y.val]? = some ar1.nodes.val[y.val] := List.getElem?_eq_getElem hi
      obtain ⟨k, hk⟩ := l1.2.2.1 no1 y.val _ lo hn
      rw [hk] at hn
      rw [BeamcProofs.CertCheck.SegStep.wArena_plain
        (BeamcProofs.CertCheck.AddSound.prefix_getElem? gB.1 hn) (by simp [decodeLeaf])] at hval
      simp [ofExtracted, isValueNode] at hval
  have cv1 := BeamcProofs.CertCheck.LiveWalk.Cov.mono gA pf.1
  have ba1 := BeamcProofs.CertCheck.LiveWalk.below_next ba
    (sstep_same (BeamcProofs.CertCheck.Rebuild.step_of_grows gA) rfl)
  have cvB := (base _ ba1 cv1).2
  refine ⟨fun hs => ?_, fun p hp hr => ?_⟩
  · exact BeamcProofs.CertCheck.PendFree.reachL_here (cvB y.val (.inl hs)) no sm wf y.val
      Relation.ReflTransGen.refl hval pend
  · exact BeamcProofs.CertCheck.PendFree.reachL_here
      ((pf.2.1 p hp).mono (BeamcProofs.CertCheck.LiveWalk.grows_trans gA gB)) no sm wf y.val hr
      hval pend

/-- **BAR-RES-NEW** in `gcMach_of_barrier`'s form (`resNew`): a `Term`-lane result is a value node. -/
theorem resNew_of_pendFree {ps : certcheck_mach.path_check.P} {lits : certcheck_word.Lits}
    {ar ar1 arB : Arena} {st stB : MState} {step : U32} {vals res : alloc.vec.Vec U32}
    (pf : PendFree ps lits (ar, st)) (ba : ar.overflow = false → Below (ar, st))
    (hv : vals.val = [] ∨ ∃ e ∈ ps.bar_res.val, e.1 = step ∧ e.2 = vals)
    (l1 : BeamcProofs.CertCheck.TgtBarrier.L1Inv ar vals.val ar1 res.val)
    (once : ∀ b ∈ ps.bars.val, b.step ≠ step)
    (base : ∀ L : Nat → Prop, (ar1.overflow = false → Below (ar1, st)) →
      BeamcProofs.CertCheck.LiveWalk.Cov L ar1 st →
      (arB.overflow = false → Below (arB, stB)) ∧ BeamcProofs.CertCheck.LiveWalk.Cov L arB stB)
    (gB : Grows ar1 arB) (fa : BeamcProofs.CertCheck.Walk.Facts arB)
    {Zn : BeamcProofs.CertCheck.Region.Zones} {R : Reads} :
    ∀ E ρ φ, Coh Zn R arB stB E ρ φ → ∀ y ∈ res.val,
      BeamcProofs.CertCheck.GcMachProd.TermNode (wArena arB) E y.val →
      ¬ StateNode stB y.val ∧ ∀ p ∈ lits.v.val, ¬ Reaches (wArena arB) p.1.val y.val :=
  fun _ _ _ _ y hy ht => resNew_val pf ba hv l1 once base gB fa y hy ht.1

/-- **After a collecting barrier, a register holding a result that is a value node of the base was
written with it**: a register the barrier's writes do not name holds what the boundary left (a kept
node of the base, not the result by `resNew`, or a new `Fresh`), and a `NONE` write binds a new
node. -/
theorem written_with {s : opt_verify.seg.Segment} {ar ar' : Arena} {st st' : MState} {step : U32}
    {results terms : Slice U32} {stp : opt_verify.seg.SymStep} {ws : alloc.vec.Vec SegWrite}
    {c : alloc.vec.Vec (U32 × U8 × U32)} {arA : Arena} {stA st2 st3 : MState}
    {v : alloc.vec.Vec U32} {R : Reads} {lits : certcheck_word.Lits}
    {roots sv : Slice opt_verify.seg.Loc} {arB : Arena} {stB : MState}
    (run : BeamcProofs.CertCheck.FinishBarrierRun.FinishRun s ar st step results terms ar' st' stp
      ws c arA stA st2 v st3)
    (out : BeamcProofs.CertCheck.ApplyGcSpec.BoundaryOut R lits ar st roots sv true c true arB stB
      arA stA)
    (no' : ar'.overflow = false)
    (rnew : ∀ y ∈ results.val, ((wArena arB)[y.val]?.any isValueNode) = true → ¬ StateNode stB y.val) :
    ∀ e ∈ st'.regs.val, e.2 ∈ results.val → ((wArena arB)[e.2.val]?.any isValueNode) = true →
      ∃ j, ∃ (hj : j < ws.val.length),
        BeamcProofs.CertCheck.FinishBarrier.WritesReg ws.val j e.1.val ∧ ws.val[j].val = e.2 := by
  intro e he hr hv
  obtain ⟨-, -, hst2, -, wi, ⟨v1, -, est'⟩, -, -, -, -, -⟩ := run
  obtain ⟨vv, T, G, Z, Mv, Pa, C, hstA, -, -, -, -, -, fgB, hlen, hreg, -⟩ := out
  have he3 : e ∈ st3.regs.val := by rw [est'] at he; exact he
  have hlt : e.2.val < arB.nodes.val.length := by
    by_contra hc
    rw [List.getElem?_eq_none (by simp only [wArena, List.length_map]; omega)] at hv
    simp at hv
  obtain ⟨fgA, -, -, -, hregs⟩ := wi
  have noA : arA.overflow = false := by
    cases hA : arA.overflow
    · rfl
    · rw [fgA.2.1 hA] at no'; cases no'
  have hBA : arB.nodes.val.length ≤ arA.nodes.val.length := fgB.1.length_le
  rcases hregs e.1.val e.2.val ⟨e, he3, rfl, rfl⟩ with
    ⟨⟨e0, he0, h1, h2⟩, -⟩ | ⟨j, -, hjl, hw, ⟨-, hy⟩ | ⟨-, hy⟩⟩
  · exfalso
    obtain ⟨Tnk, -, -, hne2⟩ := hst2
    obtain ⟨ie, ve, -, -, est2⟩ := BeamcProofs.CertCheck.FinishBarrier.new_epoch_eq hne2
    have he0A : e0 ∈ vv.val := by
      have : e0 ∈ stA.regs.val := by rw [est2] at he0; exact he0
      rw [hstA] at this; exact this
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he0A
    have hiB : i < stB.regs.val.length := by omega
    obtain ⟨-, ⟨hk, -⟩ | hf⟩ := hreg i hiB hi
    · exact rnew e.2 hr hv (.inl ⟨stB.regs.val[i], List.getElem_mem hiB, by rw [← hk, h2]⟩)
    · have := (hf noA).1
      omega
  · exact ⟨j, hjl, hw, UScalar.eq_of_val_eq hy.symm⟩
  · exfalso
    rcases hy with hy | hy
    · omega
    · rw [hy] at no'; cases no'

/-- **`written_with` at any place**: a register or a `ctx` word holding, after a collecting barrier, a result that is
a value node of the base was written with it (a carried word is a node the state before named, `carry_ne`). -/
theorem placed_with {s : opt_verify.seg.Segment} {ar ar' : Arena} {st st' : MState} {step : U32}
    {results terms : Slice U32} {stp : opt_verify.seg.SymStep} {ws : alloc.vec.Vec SegWrite}
    {c : alloc.vec.Vec (U32 × U8 × U32)} {arA : Arena} {stA st2 st3 : MState}
    {v : alloc.vec.Vec U32} {R : Reads} {lits : certcheck_word.Lits}
    {roots sv : Slice opt_verify.seg.Loc} {arB : Arena} {stB : MState}
    (run : BeamcProofs.CertCheck.FinishBarrierRun.FinishRun s ar st step results terms ar' st' stp
      ws c arA stA st2 v st3)
    (out : BeamcProofs.CertCheck.ApplyGcSpec.BoundaryOut R lits ar st roots sv true c true arB stB
      arA stA)
    (no' : ar'.overflow = false)
    (rnew : ∀ y ∈ results.val, ((wArena arB)[y.val]?.any isValueNode) = true → ¬ StateNode stB y.val)
    {A : WArena} {p : Place} {y : U32} (h : Has A st' p y.val) (hr : y ∈ results.val)
    (hv : ((wArena arB)[y.val]?.any isValueNode) = true) :
    ∃ j, ∃ (hj : j < ws.val.length), WritesP A ws.val j p ∧ ws.val[j].val = y := by
  cases p with
  | reg r =>
    obtain ⟨e, he, h1, h2⟩ := h
    have h2' : e.2 = y := UScalar.eq_of_val_eq h2
    obtain ⟨j, hj, hw, hv'⟩ := written_with run out no' rnew e he (by rw [h2']; exact hr) (by rw [h2']; exact hv)
    exact ⟨j, hj, h1 ▸ hw, hv'.trans h2'⟩
  | ctx off =>
    have noB : arB.overflow = false := by
      obtain ⟨-, -, -, -, ⟨fgA, -⟩, -⟩ := run
      obtain ⟨vv, T, G, Z, Mv, Pa, C, -, -, -, -, -, -, fgB, -⟩ := out
      cases hB : arB.overflow
      · rfl
      · rw [fgA.2.1 (fgB.2.1 hB)] at no'; cases no'
    have nc : ∀ k, (wArena arB)[y.val]? ≠ some (.Csr k) := by
      intro k hk
      rw [hk] at hv
      simp [isValueNode] at hv
    have noA : arA.overflow = false := by
      obtain ⟨-, -, -, -, ⟨fgA, -⟩, -⟩ := run
      cases hA : arA.overflow
      · rfl
      · rw [fgA.2.1 hA] at no'; cases no'
    have hyB : y.val < arB.nodes.val.length := by
      obtain ⟨w', hw'⟩ := Option.isSome_iff_exists.mp (show (wArena arB)[y.val]?.isSome by
        rw [← Option.ne_none_iff_isSome]; intro h0; rw [h0] at hv; simp at hv)
      have := (List.getElem?_eq_some_iff.mp hw').1
      simpa [wArena] using this
    obtain ⟨j, hj, hw, hv'⟩ := written_ctx run (carry_ne out noB noA hyB (.inl (rnew y hr hv)) nc) h
    exact ⟨j, hj, hw, UScalar.eq_of_val_eq hv'⟩

/-- **`resOne`** (BAR-RES-NEW, `gcMach_of_barrier`'s premise): two places holding one `Term`-lane result are one
place. Each was written with it (`placed_with`), loop 0 binds the results to the writes in order (`FinishRun`'s
`Mono`), the value-node results are distinct (`nd`, RES-NODUP: `res_distinct`), so it is one write, to one place. -/
theorem resOne_of {s : opt_verify.seg.Segment} {ar ar' : Arena} {st st' : MState} {step : U32}
    {results terms : Slice U32} {stp : opt_verify.seg.SymStep} {ws : alloc.vec.Vec SegWrite}
    {c : alloc.vec.Vec (U32 × U8 × U32)} {arA : Arena} {stA st2 st3 : MState}
    {v : alloc.vec.Vec U32} {R : Reads} {lits : certcheck_word.Lits}
    {roots sv : Slice opt_verify.seg.Loc} {arB : Arena} {stB : MState}
    (run : BeamcProofs.CertCheck.FinishBarrierRun.FinishRun s ar st step results terms ar' st' stp
      ws c arA stA st2 v st3)
    (out : BeamcProofs.CertCheck.ApplyGcSpec.BoundaryOut R lits ar st roots sv true c true arB stB
      arA stA)
    (no' : ar'.overflow = false) (fa : BeamcProofs.CertCheck.Walk.Facts arB)
    (rnew : ∀ y ∈ results.val, ((wArena arB)[y.val]?.any isValueNode) = true → ¬ StateNode stB y.val)
    (nd : ∀ m1 m2 (h1 : m1 < results.val.length) (h2 : m2 < results.val.length),
      results.val[m1] = results.val[m2] →
      ((wArena arB)[results.val[m1].val]?.any isValueNode) = true → m1 = m2)
    {Zn : BeamcProofs.CertCheck.Region.Zones} :
    ∀ E ρ φ, Coh Zn R arB stB E ρ φ → ∀ y ∈ results.val,
      BeamcProofs.CertCheck.GcMachProd.TermNode (wArena arB) E y.val →
      ∀ p1 p2, Has (wArena arB) st' p1 y.val → Has (wArena arB) st' p2 y.val → p1 = p2 := by
  intro E ρ φ _ y hr ht p1 p2 h1 h2
  have hv := ht.1
  obtain ⟨j1, hj1, hw1, hv1⟩ := placed_with run out no' rnew h1 hr hv
  obtain ⟨j2, hj2, hw2, hv2⟩ := placed_with run out no' rnew h2 hr hv
  obtain ⟨k, mono⟩ := run.2.2.2.2.2.2.2.2.2.2.1
  have hnn : ws.val[j1].val ≠ ssa_sym.sym.NONE := by
    intro hn
    rw [hv1] at hn
    obtain ⟨-, -, -, sm, -⟩ := fa
    have hlen : (wArena arB).length ≤ ssa_sym.sym.NONE.val := by
      simp only [wArena, List.length_map]
      rw [BeamcProofs.CertCheck.Coh.none_val]
      omega
    rw [hn, List.getElem?_eq_none hlen] at hv
    simp at hv
  have hj := mono.inj (P := fun t => ((wArena arB)[t.val]?.any isValueNode) = true) nd hj1 hj2 hnn
    (by show ((wArena arB)[ws.val[j1].val.val]?.any isValueNode) = true; rw [hv1]; exact hv)
    (by rw [hv1, hv2])
  subst hj
  exact hw1.inj hw2

/-- **RES-NODUP**: the results of a barrier event that are value nodes of a later arena are
distinct. Either the results are the step's paired values (`loop1_shape`), distinct by
`PairedVal.paired_results_nodup` (`nd`), or they are new nodes, `Fresh` (no value node). -/
theorem res_distinct {ar ar1 arB : Arena} {nres : Std.Usize} {vals res : alloc.vec.Vec U32}
    (hl : certcheck_mach.path_check.tgt_event_loop1 ar nres (alloc.vec.Vec.new U32) vals 0#usize =
      ok (ar1, res))
    (gB : Grows ar1 arB) (noB : arB.overflow = false) (nd : vals.val.Nodup) :
    ∀ m1 m2 (h1 : m1 < res.val.length) (h2 : m2 < res.val.length),
      res.val[m1] = res.val[m2] →
      ((wArena arB)[res.val[m1].val]?.any isValueNode) = true → m1 = m2 := by
  intro m1 m2 h1 h2 he hv
  have l1 := BeamcProofs.CertCheck.TgtBarrier.loop1_spec hl rfl
  have no1 : ar1.overflow = false := BeamcProofs.CertCheck.LiveWalk.ovf_of_grows gB noB
  rcases BeamcProofs.CertCheck.TgtBarrier.loop1_shape hl with heq | hnew
  · have nd' : res.val.Nodup := heq ▸ nd
    exact (List.Nodup.getElem_inj_iff nd').mp he
  · exfalso
    obtain ⟨lo, hi⟩ := hnew.1 _ (List.getElem_mem h1) no1
    have hn : ar1.nodes.val[res.val[m1].val]? = some ar1.nodes.val[res.val[m1].val] :=
      List.getElem?_eq_getElem hi
    obtain ⟨k, hk⟩ := l1.2.2.1 no1 _ _ lo hn
    rw [hk] at hn
    rw [BeamcProofs.CertCheck.SegStep.wArena_plain
      (BeamcProofs.CertCheck.AddSound.prefix_getElem? gB.1 hn) (by simp [decodeLeaf])] at hv
    simp [ofExtracted, isValueNode] at hv

/-- **The event's paired values are distinct**: they are an entry of the start's pairing table
(`BarParts`), which the walk keeps (`walkRun_barRes`) and `paired_results` made of distinct values
(`PairedVal.paired_results_nodup`; no overflow at the table's arena). -/
theorem vals_nodup {s : opt_verify.seg.Segment} {ch : Slice U32}
    {cfg : BeamcProofs.CertCheck.CutWalk.SmfCtx}
    {x0 : BeamcProofs.RouteB.Checker.Walk.WState} {q0 : BeamcProofs.CertCheck.CutWalk.SmfState}
    {n : Nat}
    {y : BeamcProofs.RouteB.Checker.Walk.WState} {ps : certcheck_mach.path_check.P}
    {q : BeamcProofs.CertCheck.CutWalk.SmfState}
    {env : alloc.vec.Vec U32} {rd : alloc.vec.Vec Bool} {lits : certcheck_word.Lits}
    {bf : alloc.vec.Vec (U32 × U32 × Usize)} {br : alloc.vec.Vec (U32 × alloc.vec.Vec U32)}
    {tr : alloc.vec.Vec U32} {al : alloc.vec.Vec (U32 × alloc.vec.Vec U32)} {sLo sHi : Std.I64}
{lt : alloc.vec.Vec (U32 × alloc.vec.Vec U64)}
    (w : BeamcProofs.CertCheck.CutWalk.WalkRun s ch cfg x0
      (BeamcProofs.CertCheck.CutWalk.startP env rd lits bf br tr al sLo sHi lt) q0 n y ps q)
    {ar ar4 : Arena} {f : BeamcCore.Opt.ssa.SsaFunction} {pc : BeamcCore.Opt.opt_verify.cut.PathCert}
    {px : BeamcCore.Opt.certfmt.PathExt} {rd' : Slice Bool}
    (hp : certcheck_mach.path_check.paired_results ar f pc px rd' = ok (some br, ar4))
    (ho : ar4.overflow = false) {step : U32} {vals : alloc.vec.Vec U32}
    (hv : vals.val = [] ∨ ∃ e ∈ ps.bar_res.val, e.1 = step ∧ e.2 = vals) : vals.val.Nodup := by
  rcases hv with h0 | ⟨e, he, -, rfl⟩
  · rw [h0]; exact List.nodup_nil
  · rw [BeamcProofs.CertCheck.ResVal.walkRun_barRes w] at he
    exact BeamcProofs.CertCheck.PairedVal.paired_results_nodup hp ho e he

end BeamcProofs.CertCheck.BarResNew
