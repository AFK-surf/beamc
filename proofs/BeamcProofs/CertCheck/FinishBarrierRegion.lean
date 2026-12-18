import BeamcProofs.CertCheck.FinishBarrierWalk

/-!
# `BAR-REGION`: the region facts after a non-collecting barrier (RC, 12-18)

`cohAt_finishBarrier_nc` takes the new state's region facts as its premise `region`. They hold
in the zones before the barrier (`Zn' = Zn`), for every coherent valuation and every extension
`Ex` / `ρx` over the arena the barrier grew:

* `stack` / `ctx`: the bases are the environment's (`Ex` keeps `spEntry` / `ctx`) and the stack
  bounds do not change;
* `alloc`: empty, `new_epoch` sets `room = 0`;
* `term`: a term already in `st.terms` is an old node, its word is the old one (`ρx_old`) and its
  `TermWord` the old one (`tags` / `sizes` do not change); a term the barrier appends and that was
  not a term before is a result node, and a `TermWord` needs a boxed / list tag fact on it. The
  checker records tag facts on any node (`branch_facts`, `certcheck_mach.rs:440-459`), so this is
  the premise `untagged` (`BAR-RESULT-UNTAGGED`): no boxed / list tag fact names such a result
  before the barrier. A `Fresh` result is made by `tgt_event` right before the barrier and held
  by nothing; a paired result's `Val` node is the value the barrier defines, held by no register
  before it (LV 04:30).
-/

namespace BeamcProofs.CertCheck.FinishBarrierRegion

open Aeneas Aeneas.Std Result
open BeamcCore.CertCheck
open BeamcProofs.RouteB.Checker.MachInv
open BeamcProofs.SsaSym.W
open BeamcProofs.CertCheck.Coh
open BeamcProofs.CertCheck.SubstState
open BeamcProofs.CertCheck.Extend
open BeamcProofs.CertCheck.SegStep
open BeamcProofs.CertCheck.Walk
open BeamcProofs.CertCheck.Region
open BeamcProofs.CertCheck.FinishBarrierWalk

/-- A loop whose body keeps an invariant and decreases a measure returns a value satisfying what
every exit from an invariant state guarantees (as `RewriteSubst.loop_total_with`). -/
private theorem loop_total_with {State Output : Type}
    (body : State → Result (ControlFlow State Output)) (remaining : State → Nat)
    (invariant : State → Prop) (result : Output → Prop)
    (step : ∀ state, invariant state →
      (∃ out, body state = ok (.done out) ∧ result out) ∨
        (∃ next, body state = ok (.cont next) ∧ invariant next ∧ remaining next < remaining state)) :
    ∀ state, invariant state → ∃ out, loop body state = ok out ∧ result out := by
  intro state
  induction rank : remaining state using Nat.strong_induction_on generalizing state with
  | _ n ih =>
    intro valid
    rw [loop.eq_1]
    obtain ⟨out, finished, holds⟩ | ⟨next, continued, nextValid, decreases⟩ := step state valid
    · exact ⟨out, by simp only [finished, bind_ok], holds⟩
    · obtain ⟨out, run, holds⟩ := ih (remaining next) (rank ▸ decreases) next rfl nextValid
      exact ⟨out, by simp only [continued, bind_ok, run], holds⟩

private theorem next_usize (k : Usize) (room : k.val + 1 ≤ Usize.max) :
    ∃ next : Usize, k + 1#usize = ok next ∧ next.val = k.val + 1 := by
  have := UScalar.add_equiv k 1#usize
  cases h : k + 1#usize <;> simp_all; scalar_tac

/-- `contains` finds every member (the converse of `Region.contains_mem`). -/
theorem contains_complete {xs : Slice U32} {x : U32} (h : x ∈ xs.val) :
    certcheck_mach.contains xs x = ok true := by
  unfold certcheck_mach.contains certcheck_mach.contains_loop
  show loop (fun p : Usize × Bool => certcheck_mach.contains_loop.body xs x p.1 p.2)
    (0#usize, false) = ok true
  obtain ⟨out, run, hout⟩ := loop_total_with
    (fun p : Usize × Bool => certcheck_mach.contains_loop.body xs x p.1 p.2)
    (fun p : Usize × Bool => xs.val.length - p.1.val)
    (fun p => p.1.val ≤ xs.val.length ∧ (p.2 = true ∨ x ∈ xs.val.drop p.1.val))
    (fun b => b = true) (by
      rintro ⟨i, f⟩ ⟨hle, hinv⟩
      dsimp only at hle hinv ⊢
      unfold certcheck_mach.contains_loop.body
      try dsimp only
      cases f with
      | true =>
        by_cases hi : i < Slice.len xs
        · simp only [hi, ↓reduceIte]
          exact .inl ⟨true, rfl, rfl⟩
        · simp only [hi, ↓reduceIte]
          exact .inl ⟨true, rfl, rfl⟩
      | false =>
        have hx : x ∈ xs.val.drop i.val := by
          rcases hinv with hf | hx
          · cases hf
          · exact hx
        by_cases hi : i < Slice.len xs
        · have hi' : i.val < xs.val.length := by simpa [Slice.len] using hi
          have hmax : xs.val.length ≤ Usize.max := xs.property
          obtain ⟨nx, hnx, hnxv⟩ := next_usize i (by omega)
          have hidx : Slice.index_usize xs i = ok (xs.val[i.val]'hi') := by
            simp only [Slice.index_usize, Slice.getElem?_Usize_eq, List.getElem?_eq_getElem hi']
          simp only [hi, ↓reduceIte, Bool.false_eq_true, hidx, hnx, bind_ok]
          refine .inr ⟨_, rfl, ⟨?_, ?_⟩, ?_⟩
          · dsimp only; omega
          swap
          · dsimp only; omega
          dsimp only
          by_cases e : xs.val[i.val]'hi' = x
          · exact .inl (by simp [e])
          · refine .inr ?_
            rw [List.drop_eq_getElem_cons hi'] at hx
            rcases List.mem_cons.mp hx with hx | hx
            · exact absurd hx.symm e
            · simpa [hnxv] using hx
        · have hi' : ¬ i.val < xs.val.length := by simpa [Slice.len] using hi
          rw [List.drop_eq_nil_of_le (by omega)] at hx
          cases hx) (0#usize, false) ⟨by simp, .inr (by simpa using h)⟩
  rw [run, hout]

set_option maxHeartbeats 3000000 in
/-- **`BAR-REGION`, the region half**: after an accepted `finish_barrier` of a non-collecting
barrier the new state's region facts hold in the old zones, for every coherent valuation before
it and every extension over the grown arena. -/
theorem region_finishBarrier_nc {s : opt_verify.seg.Segment} {ar ar' : Arena}
    {st st' : MState} {step : U32} {results terms : Slice U32} {cur cur' : certcheck_mach.Cursor}
    (h : certcheck_mach.finish_barrier ar s st step results terms cur = ok (true, ar', st', cur'))
    (nc : ∀ stp, s.steps.val[step.val]? = some stp → ∀ op imm args roots,
      stp.kind = .Barrier op imm args roots → certcheck_mach.barrier_collects op = ok false)
    (sorted : BeamcProofs.CertCheck.RegFile.Sorted st.regs.val) (rb : RegionBelow st ar.nodes.val.length)
    (untagged : ∀ t ∈ terms.val, t ∉ st.terms.val → ∀ tag,
      certcheck_mach.fact_of (alloc.vec.Vec.deref st.tags) t = ok tag →
      tag ≠ abi.TAG_PRIMARY_BOXED ∧ tag ≠ abi.TAG_PRIMARY_LIST)
    {Zn : Zones} {R : Reads} (E : WEnv) (ρ : Nat → BitVec 64) (φ : Nat → FlagState)
    (hc : Coh Zn R ar st E ρ φ) (fv : Nat → BitVec 64) (flv : Nat → FlagState) :
    RegionFacts Zn (Ex (wArena ar') ar.nodes.val.length E ρ φ fv flv)
      (ρx (wArena ar') ar.nodes.val.length E ρ φ fv flv) st' := by
  have out := FinishBarrier.finish_barrier_spec h (fun stp c1 ar1 st1 ws hs hg => by
    obtain ⟨-, -, rfl⟩ := barrierGc_nc hg (nc stp hs)
    exact sorted)
  obtain ⟨stp, ws, c1, ar1, st1, st2, v, st3, hstp, hg, hst2, hv, wi, ⟨v1, hv1, est'⟩, -, -⟩ := out
  obtain ⟨hc1, e1, e2⟩ := barrierGc_nc hg (nc stp hstp)
  subst ar1 st1
  obtain ⟨ie, ve, hie, -, est2⟩ := FinishBarrier.new_epoch_eq hst2
  obtain ⟨fg, est3, -, -, -, -⟩ := wi
  -- the region fields of the new state
  have lo' : st'.stack_lo = st.stack_lo := by rw [est', est3, est2]
  have hi' : st'.stack_hi = st.stack_hi := by rw [est', est3, est2]
  have tags' : st'.tags = st.tags := by rw [est', est3, est2]
  have sizes' : st'.sizes = st.sizes := by rw [est', est3, est2]
  have room' : st'.room = 0#i64 := by rw [est', est3, est2]
  have terms' : st'.terms.val = st.terms.val ++ terms.val := by
    rw [est', est3]; show v.val = _; rw [hv, est2]
  have hsp : (Ex (wArena ar') ar.nodes.val.length E ρ φ fv flv).spEntry = E.spEntry := rfl
  have hctx : (Ex (wArena ar') ar.nodes.val.length E ρ φ fv flv).ctx = E.ctx := rfl
  have old := hc.region
  refine ⟨fun k w hw hs => ?_, fun k hk => ?_, fun b k w hw hh => ?_, fun b k w hw ht => ?_⟩
  · have hs' : StackWord k w st := by
      unfold StackWord at hs ⊢; rw [lo', hi'] at hs; exact hs
    rw [hsp]; exact old.stack k w hw hs'
  · rw [hctx]; exact old.ctx k hk
  · exfalso
    have h2 := hh.2.1
    rw [room'] at h2
    scalar_tac
  · obtain ⟨hcon, hw8, tag, hft, hbt⟩ := ht
    rw [tags'] at hft
    have hbt' : boxedTest tag k b st = ok true ∨ consTest tag k = ok true := by
      unfold boxedTest at hbt ⊢; rw [sizes'] at hbt; exact hbt
    have hmem : b ∈ st'.terms.val := by
      simpa [alloc.vec.Vec.deref] using contains_mem hcon
    rw [terms'] at hmem
    by_cases hb : b ∈ st.terms.val
    · have hcon0 : certcheck_mach.contains (alloc.vec.Vec.deref st.terms) b = ok true :=
        contains_complete (by simpa [alloc.vec.Vec.deref] using hb)
      have tw : TermWord b k w st := ⟨hcon0, hw8, tag, hft, hbt'⟩
      have hlt : b.val < ar.nodes.val.length := rb.2 b hb
      rw [ρx_old hlt]; exact old.term b k w hw tw
    · have hb2 : b ∈ terms.val := by
        rcases List.mem_append.mp hmem with hx | hx
        · exact absurd hx hb
        · exact hx
      obtain ⟨n1, n2⟩ := untagged b hb2 hb tag hft
      exfalso
      rcases hbt' with hx | hx
      · unfold boxedTest at hx; rw [if_neg n1] at hx; simp at hx
      · unfold consTest at hx; rw [if_neg n2] at hx; simp at hx

/-- **`BAR-REGION` in `cohAt_finishBarrier_nc`'s premise form** (`Zn' = Zn`). -/
theorem region_premise_nc (R' : Reads) {s : opt_verify.seg.Segment} {ar ar' : Arena}
    {st st' : MState} {step : U32} {results terms : Slice U32} {cur cur' : certcheck_mach.Cursor}
    (h : certcheck_mach.finish_barrier ar s st step results terms cur = ok (true, ar', st', cur'))
    (nc : ∀ stp, s.steps.val[step.val]? = some stp → ∀ op imm args roots,
      stp.kind = .Barrier op imm args roots → certcheck_mach.barrier_collects op = ok false)
    (sorted : BeamcProofs.CertCheck.RegFile.Sorted st.regs.val) (rb : RegionBelow st ar.nodes.val.length)
    (untagged : ∀ t ∈ terms.val, t ∉ st.terms.val → ∀ tag,
      certcheck_mach.fact_of (alloc.vec.Vec.deref st.tags) t = ok tag →
      tag ≠ abi.TAG_PRIMARY_BOXED ∧ tag ≠ abi.TAG_PRIMARY_LIST)
    {Zn : Zones} {R : Reads} {ma : Nat → Option BeamcProofs.Sim.Memory} :
    ∀ E ρ φ, Coh Zn R ar st E ρ φ → E.memAt = ma →
      RegionFacts Zn
        (Ex (wArena ar') ar.nodes.val.length E ρ φ (moveWord R' ar.nodes.val.length st')
          (fun _ => (none, none)))
        (ρx (wArena ar') ar.nodes.val.length E ρ φ (moveWord R' ar.nodes.val.length st')
          (fun _ => (none, none))) st' :=
  fun E ρ φ hc _ => region_finishBarrier_nc h nc sorted rb untagged E ρ φ hc _ _

end BeamcProofs.CertCheck.FinishBarrierRegion
