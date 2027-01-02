import BeamcProofs.CertCheck.AliveOpen
import BeamcProofs.CertCheck.BarRetReg
import BeamcProofs.CertCheck.CtxSlotsSub
import BeamcProofs.CertCheck.BarStepOnce
import BeamcProofs.CertCheck.BarTermRoots
import BeamcProofs.CertCheck.BarZone
import BeamcProofs.CertCheck.CmpOperands
import BeamcProofs.CertCheck.CsrHomesOk
import BeamcProofs.CertCheck.CsrHomesWalk
import BeamcProofs.CertCheck.HeapZoneOf
import BeamcProofs.CertCheck.NoNewValue
import BeamcProofs.CertCheck.PendBarrier
import BeamcProofs.CertCheck.RaisedEntry
import BeamcProofs.CertCheck.RetWord
import BeamcProofs.CertCheck.SlotAddrNoVal

/-!
# BAR-TGT: the checker's half at a call of an accepted path (LV)

`barTgt_walk` proves `EventStep.BarTgt` at a `Barrier` event of an accepted path from the machine's half (`BarMach`: the
zones, the registers no result is in, one function `g` that moves every root's word) and the returned word (`retW`: a
`Term` value's word, at a place the call returns in, or `THE_NON_VALUE` of a call that raised, where the path names the results,
`ResNamed`; the value map after is `excVn`'s). It is `StepFacts.resume`'s `tgt` (`RouteB/Checker/StepsOwed.lean`), so of
`StepsOwe.step`; RULES BAR-TGT, BAR-RES-REPR.

* `barrier_base`: a barrier's run field by field, from the boundary's base to the state after;
* `bar_lits_kept`: the literals the barrier keeps are GC-stable;
* `pendVal_of_src`: what the source's half says of the pending results, at the target's arena;
* `bar_mem_noVal`: no address of the memory words after it reaches a value node;
* `barSite_of`: `BarSite`, from the machine's half;
* `bar_once`: a barrier's step is new to the walk;
* `ret_repr`: what a paired result means after the call;
* `barPrem_walk` / `barTgt_walk`: `CPrem`, and `BarTgt`.

x86-64 only: `BarMach.saved` and `barSite_of` name `Arch.x86`, the one architecture whose runs supply them.
-/

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.CertCheck.BarTgtWalk

open BeamcCore.CertCheck
open BeamcProofs.CertCheck.AddSound (prefix_getElem? Grows)
open BeamcProofs.CertCheck.AliveCollect (UnbLane)
open BeamcProofs.CertCheck.ApplyGc (ubS)
open BeamcProofs.CertCheck.ApplyGcSpec (BoundaryOut)
open BeamcProofs.CertCheck.BarResPin (fzOf fzNew_of)
open BeamcProofs.CertCheck.BarPlace (Place Has)
open BeamcProofs.CertCheck.BarRetReg (OnlyRets OnlyPlaces RegPlaces)
open BeamcProofs.CertCheck.BarTerms (TermLeaf)
open BeamcProofs.CertCheck.Coh (Coh wArena_prefix)
open BeamcProofs.CertCheck.Collect (unbVal)
open BeamcProofs.CertCheck.CsrHomesAt (HomesTab)
open BeamcProofs.CertCheck.CsrSiteMach (CsrHomesHeld)
open BeamcProofs.CertCheck.CutWalk
open BeamcProofs.CertCheck.EvalStable (MachTree evalC)
open BeamcProofs.CertCheck.EventBarrier (BarParts CPrem)
open BeamcProofs.CertCheck.Extend (NoNewVal)
open BeamcProofs.CertCheck.FactDefs (NodeFacts FactsKept)
open BeamcProofs.CertCheck.FilterLits (LitsKeptS)
open BeamcProofs.CertCheck.FinishBarrierRun (FinishRun)
open BeamcProofs.CertCheck.GcMachBarrier (BarSite BarLive)
open BeamcProofs.CertCheck.GcMachProd (CsrSite LitsKept TermNode)
open BeamcProofs.CertCheck.GcTgtWalk (Arena)
open BeamcProofs.CertCheck.HeapZoneOf (TermLane)
open BeamcProofs.CertCheck.HomesSp (HomesInv SpTerm)
open BeamcProofs.CertCheck.Live (StateNode Reaches)
open BeamcProofs.CertCheck.LiveWalk (Cov)
open BeamcProofs.CertCheck.PendPin
open BeamcProofs.CertCheck.Region (Zones)
open BeamcProofs.CertCheck.ResVal (ResVal)
open BeamcProofs.CertCheck.RetWord (pwOf wordAt)
open BeamcProofs.CertCheck.SubstState (Below)
open BeamcProofs.CertCheck.Walk (CohAtP Facts ValUniq InArena AliveIn Grow)
open BeamcProofs.CertCheck.WalkGcStep (Slots8 SavedKeep)
open BeamcProofs.CertCheck.ZonesIn (ZonesIn)
open BeamcProofs.RouteB.Checker.MachInv
open BeamcProofs.RouteB.Checker.Walk (WState Iter)
open BeamcProofs.RouteB.Checker.WalkStateAt (iter_grow good_of_event)
open BeamcProofs.Sim (FullRepr LaneRepr)
open BeamcProofs.Sim.MachEv (heapView)
open BeamcProofs.SsaSym (Env)
open BeamcProofs.SsaSym.W
open BeamcProofs.Spec FullMachine

variable {World : Type}

/-! ## A barrier's run, field by field -/

/-- Prefix invariance of `evalSp` on a `SpTerm` node. -/
private theorem evalSp_eq_prefix {A B : WArena} (pre : A <+: B) {sp : BitVec 64} :
    ∀ x, BeamcProofs.CertCheck.HomesSp.SpTerm A x → evalSp sp B x = evalSp sp A x := by
  intro x
  induction x using Nat.strong_induction_on with
  | ind x ih =>
    intro ht
    obtain ⟨w, hw, hs⟩ := ht x .refl
    have hwB := prefix_getElem? pre hw
    cases w <;> simp [BeamcProofs.CertCheck.HomesSp.SpAddrNode] at hs
    · simp only [evalSp, hw, hwB]
    · simp only [evalSp, hw, hwB]
    · rename_i a b
      rw [evalSp, hwB, evalSp, hw]; dsimp only
      split
      · rename_i hab
        rw [ih a.val hab.1 (fun y hy => ht y (.head ⟨_, hw, rfl, a, by simp [BeamcProofs.CertCheck.EvalStable.kidsW], rfl⟩ hy)),
            ih b.val hab.2 (fun y hy => ht y (.head ⟨_, hw, rfl, b, by simp [BeamcProofs.CertCheck.EvalStable.kidsW], rfl⟩ hy))]
      · rfl
    · rename_i a b
      rw [evalSp, hwB, evalSp, hw]; dsimp only
      split
      · rename_i hab
        rw [ih a.val hab.1 (fun y hy => ht y (.head ⟨_, hw, rfl, a, by simp [BeamcProofs.CertCheck.EvalStable.kidsW], rfl⟩ hy)),
            ih b.val hab.2 (fun y hy => ht y (.head ⟨_, hw, rfl, b, by simp [BeamcProofs.CertCheck.EvalStable.kidsW], rfl⟩ hy))]
      · rfl

/-- If `base_off ar a = ok (b, k)`, then `b` is reachable from `a` in `wArena ar`. -/
private theorem base_off_reaches {ar : Arena} {a b : U32} {k : I64}
    (h : certcheck_mach.base_off ar a = ok (b, k)) : Reaches (wArena ar) a.val b.val := by
  unfold certcheck_mach.base_off at h
  obtain ⟨n, hn, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  have hn' := BeamcProofs.CertCheck.ArenaFacts.get_ok hn
  cases n
  all_goals first
    | (have e := Result.ok_injective h; cases e; exact .refl)
    | skip
  · rename_i b' k'
    have hw := BeamcProofs.CertCheck.Rebuild.w_plain hn' (by simp [decodeLeaf])
    obtain ⟨n1, hn1, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    cases n1
    all_goals first
      | (have e := Result.ok_injective h; cases e; exact .refl)
      | skip
    rename_i c
    obtain ⟨i, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    have e := Result.ok_injective h; simp only [Prod.mk.injEq] at e; obtain ⟨rfl, -⟩ := e
    exact .single ⟨.Add b' k', hw, rfl, b', by simp [BeamcProofs.CertCheck.EvalStable.kidsW], rfl⟩
  · rename_i b' k'
    have hw := BeamcProofs.CertCheck.Rebuild.w_plain hn' (by simp [decodeLeaf])
    obtain ⟨n1, hn1, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    cases n1
    all_goals first
      | (have e := Result.ok_injective h; cases e; exact .refl)
      | skip
    rename_i c
    obtain ⟨i, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    obtain ⟨i1, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    have e := Result.ok_injective h; simp only [Prod.mk.injEq] at e; obtain ⟨rfl, -⟩ := e
    exact .single ⟨.Sub b' k', hw, rfl, b', by simp [BeamcProofs.CertCheck.EvalStable.kidsW], rfl⟩

/-- **From the boundary's base to the state after the barrier.** The base is a `Step` from the start, keeps the walk's
cover (the last clause) and the arenas only grow; the state after has the base's `unboxed`, the carried words and the written ones, and the
collected terms with the new ones. -/
theorem barrier_base {R : Reads} {lits : certcheck_word.Lits} {s : opt_verify.seg.Segment} {ar1 ar2 arA arB : Arena}
    {st st2 stA stB stN st3 : certcheck_mach.MState} {step : U32} {results terms : Slice U32}
    {stp : opt_verify.seg.SymStep} {ws : alloc.vec.Vec SegWrite} {c : alloc.vec.Vec (U32 × U8 × U32)}
    {v : alloc.vec.Vec U32} {roots sv : Slice opt_verify.seg.Loc}
    (run : FinishRun s ar1 st step results terms ar2 st2 stp ws c arA stA stN v st3)
    (out : BoundaryOut R lits ar1 st roots sv true c true arB stB arA stA)
    (hcol : ∃ op imm args roots, stp.kind = .Barrier op imm args roots ∧
      certcheck_mach.barrier_collects op = ok true) :
    BeamcProofs.CertCheck.Coh.Step (ar1, st) (arB, stB) ∧ Grows arB arA ∧ Grows arA ar2 ∧
      st2.unboxed = stB.unboxed ∧
      st2.mem.val = c.val ++ BeamcProofs.CertCheck.FinishBarrier.memWrites ws.val ∧ st2.terms.val = stA.terms.val ++ terms.val ∧ st2.tags = stA.tags ∧
      st2.sizes = stA.sizes ∧
      ∀ L : Nat → Prop, (ar1.overflow = false → Below (ar1, st)) → Cov L ar1 st →
        (arB.overflow = false → Below (arB, stB)) ∧ Cov L arB stB := by
  obtain ⟨-, -, ⟨Tnk, -, hTnk_col, hst2⟩, hvt, wi, ⟨v1, -, rfl⟩, -, -, -, -, -, mr⟩ := run
  obtain ⟨ie, ve, -, -, rfl⟩ := BeamcProofs.CertCheck.FinishBarrier.new_epoch_eq hst2
  obtain ⟨fg, est3, -⟩ := wi
  obtain ⟨vv, T, G, Z, Mv, Pa, C, rfl, -, ch, -, -, -, g12, -, -, -, -, -, -, base, -⟩ := out
  have hu := congrArg certcheck_mach.MState.unboxed est3
  have ht := congrArg certcheck_mach.MState.terms est3
  have hg := congrArg certcheck_mach.MState.tags est3
  have hz := congrArg certcheck_mach.MState.sizes est3
  refine ⟨ch.1, ⟨g12.1, g12.2.1⟩, ⟨fg.1, fg.2.1⟩, hu, mr.mem, ?_, hg, hz, base⟩
  obtain ⟨op, imm, args, roots, hk, hc⟩ := hcol
  have eT := hTnk_col op imm args roots hk hc
  rw [eT] at hvt
  exact (congrArg (fun x => x.val) ht).trans hvt

/-- **The literals a collecting barrier keeps are GC-stable**, or tag tests no collection changes. -/
theorem bar_lits_kept {s : opt_verify.seg.Segment} {ar ar2 : Arena} {st st2 : certcheck_mach.MState}
    {ps ps1 : certcheck_mach.path_check.P} {cur cur2 : certcheck_mach.Cursor} {step op imm args}
    (h : certcheck_mach.path_check.tgt_event ar s st ps cur (.Barrier step op imm args) =
      ok ((opt_verify.VALID, none), ar2, st2, ps1, cur2))
    (hcol : certcheck_mach.barrier_collects op = ok true) :
    LitsKeptS (wArena ar2) st2.epoch.val (ubS st2) ps1.lits := by
  unfold certcheck_mach.path_check.tgt_event at h
  simp only at h
  peel_bind h as i
  peel_bind h as ss
  peel_bind h as nres
  peel_bind h as ⟨v, v1, l, v2, vl, v3, i1, i2, i3, i4, i5, v4, v5, i6, i7, i8r, v6, v7', v8', v9g, isLo, isHi, v10a, vmv, vps, vsd, vals⟩
  change (Std.bind _ _) = _ at h
  peel_bind h as ⟨ar1, res⟩
  change (Std.bind _ _) = _ at h
  peel_bind h as prev
  change (Std.bind _ _) = _ at h
  peel_bind h as terms
  change (Std.bind _ _) = _ at h
  peel_bind h as ⟨b, ar3, st1, cur1⟩
  change (ite _ _ _) = _ at h
  rw [ite_eq_iff] at h
  rcases h with ⟨-, h⟩ | ⟨-, h⟩
  · peel_bind h as L
    peel_bind h as v13
    peel_bind h
    peel_bind h
    peel_bind h
    peel_bind h as b1 with hb1
    obtain rfl := Result.ok_injective (hb1.symm.trans hcol)
    change (ite _ _ _) = _ at h
    rw [ite_eq_iff] at h
    rcases h with ⟨-, h⟩ | ⟨hne, -⟩
    · peel_bind h as l1 with hfl
      peel_bind h
      peel_bind h
      peel_bind h
      have e := Result.ok_injective h
      simp only [Prod.mk.injEq, true_and] at e
      obtain ⟨rfl, rfl, rfl, -⟩ := e
      exact BeamcProofs.CertCheck.FilterLits.filter_lits_spec hfl
    · exact absurd rfl hne
  · have e := Result.ok_injective h
    simp only [Prod.mk.injEq] at e
    exact absurd e.1.1 (by simp [certcheck.CC_SYNC, opt_verify.VALID])

/-- **SLOT-ADDR-NOVAL at a barrier**: every address the boundary carries reaches no value node (as
`SlotAddrNoVal.addrNoVal_of_out` at a `Gc` step). -/
theorem addrNoVal_barrier {R : Reads} {lits : certcheck_word.Lits} {ar arA arB : Arena}
    {st stA stB : certcheck_mach.MState} {roots sv : Slice opt_verify.seg.Loc} {en : Bool}
    {c : alloc.vec.Vec (U32 × U8 × U32)} (out : BoundaryOut R lits ar st roots sv en c true arB stB arA stA)
    (homes : ∀ r a, (r, a) ∈ stB.csr_homes.val → SpTerm (wArena arB) a.val) :
    ∀ e ∈ c.val, ∀ y w, Reaches (wArena arB) e.1.val y → (wArena arB)[y]? = some w → isValueNode w = false := by
  obtain ⟨v, T, G, Z, Mv, Pa, C, -, -, -, -, -, hcar, -⟩ := out
  intro e he
  rcases hcar rfl e he with ⟨⟨-, hsp⟩, -⟩ | ⟨-, -, ⟨r, hr, hne, -⟩, -⟩ | hcx | ⟨-, ⟨-, hsp⟩, -⟩
  · exact BeamcProofs.CertCheck.HomesSp.spTerm_noVal hsp
  · obtain ⟨r', hm⟩ := BeamcProofs.CertCheck.ApplyGc.csr_home_slot_mem hr hne
    exact BeamcProofs.CertCheck.HomesSp.spTerm_noVal (homes r' e.1 hm)
  · exact hcx.2.2.2.2.2.1
  · exact BeamcProofs.CertCheck.HomesSp.spTerm_noVal hsp

/-- **SLOT-ADDR-NOVAL after a barrier**: an address its writes add is one of a `ctx` x register. -/
theorem bar_mem_noVal {R : Reads} {lits : certcheck_word.Lits} {s : opt_verify.seg.Segment} {ar1 ar2 arA arB : Arena}
    {st st2 stA stB stN st3 : certcheck_mach.MState} {step : U32} {results terms : Slice U32}
    {stp : opt_verify.seg.SymStep} {ws : alloc.vec.Vec SegWrite} {c : alloc.vec.Vec (U32 × U8 × U32)}
    {v : alloc.vec.Vec U32} {roots sv : Slice opt_verify.seg.Loc}
    (run : FinishRun s ar1 st step results terms ar2 st2 stp ws c arA stA stN v st3)
    (out : BoundaryOut R lits ar1 st roots sv true c true arB stB arA stA)
    (homes : ∀ r a, (r, a) ∈ stB.csr_homes.val → SpTerm (wArena arB) a.val)
    (hcol : ∃ op imm args roots, stp.kind = .Barrier op imm args roots ∧
      certcheck_mach.barrier_collects op = ok true) :
    ∀ e ∈ st2.mem.val, ∀ y w, Reaches (wArena arB) e.1.val y → (wArena arB)[y]? = some w → isValueNode w = false := by
  obtain ⟨stepB, -, -, -, emem, -⟩ := barrier_base run out hcol
  intro e he y w hr hw
  rw [emem] at he
  rcases List.mem_append.mp he with h | h
  · exact addrNoVal_barrier out homes e h y w hr hw
  · have mr := run.2.2.2.2.2.2.2.2.2.2.2
    have hx := (BeamcProofs.CertCheck.FinishBarrierRun.ctxXNode_of (mr.vals e h).2.1).mono stepB.1.1
    obtain ⟨w', hw', hc⟩ := hx.reach hr
    rw [hw] at hw'
    cases hw'
    rcases hc with rfl | ⟨_, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl

private theorem regSet_terms {st st' : certcheck_mach.MState} {r x : U32}
    (h : certcheck_mach.reg_set st r x = ok st') : st'.terms = st.terms := by
  unfold certcheck_mach.reg_set at h
  obtain ⟨i, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  try dsimp only at h
  split at h
  · obtain ⟨⟨k, v⟩, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    change (if k = r then _ else _) = _ at h
    split at h
    · obtain ⟨⟨⟨k3, _⟩, back⟩, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      rw [← Result.ok_injective h]
    · obtain ⟨w, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      rw [← Result.ok_injective h]
  · obtain ⟨w, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    rw [← Result.ok_injective h]

private theorem finish_barrier_loop2_terms {ar ar' : Arena} {st st' : certcheck_mach.MState}
    {ws : alloc.vec.Vec opt_verify.seg.Write} {ok1 : Bool} {j : Std.Usize}
    (h : certcheck_mach.finish_barrier_loop2 ar st ws ok1 j = ok (ar', st')) :
    st'.terms = st.terms := by
  unfold certcheck_mach.finish_barrier_loop2 at h
  refine BeamcProofs.Opt.Escape.loop_success
    (fun (x : Arena × certcheck_mach.MState × Std.Usize) =>
      certcheck_mach.finish_barrier_loop2.body ws ok1 x.1 x.2.1 x.2.2)
    (fun x => x.2.1.terms = st.terms) (fun y => y.2.terms = st.terms) ?_ ?_ _ _ rfl h
  · rintro ⟨a1, s1, j1⟩ ⟨a2, s2, j2⟩ ht hs
    unfold certcheck_mach.finish_barrier_loop2.body at hs
    dsimp only at hs ht ⊢
    split at hs
    · split at hs
      · obtain ⟨w, -, hs⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hs
        obtain ⟨⟨a3, v⟩, -, hs⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hs
        obtain ⟨s3, h3, hs⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hs
        obtain ⟨j3, -, hs⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hs
        have he := Result.ok_injective hs
        simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at he
        obtain ⟨_, rfl, _⟩ := he
        have : s3.terms = s1.terms := by
          cases hl : w.loc <;> simp only [hl] at h3
          · exact regSet_terms h3
          · rw [← Result.ok_injective h3]
          · rw [← Result.ok_injective h3]
        exact this.trans ht
      · simp at hs
    · simp at hs
  · rintro ⟨a1, s1, j1⟩ ⟨a2, s2⟩ ht hs
    unfold certcheck_mach.finish_barrier_loop2.body at hs
    dsimp only at hs ht ⊢
    split at hs
    · split at hs
      · obtain ⟨w, -, hs⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hs
        obtain ⟨⟨a3, v⟩, -, hs⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hs
        obtain ⟨s3, -, hs⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hs
        obtain ⟨j3, -, hs⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hs
        simp at hs
      · have he := Result.ok_injective hs
        simp only [ControlFlow.done.injEq, Prod.mk.injEq] at he
        rw [← he.2]; exact ht
    · have he := Result.ok_injective hs
      simp only [ControlFlow.done.injEq, Prod.mk.injEq] at he
      rw [← he.2]; exact ht

private theorem finish_barrier_terms_det {s : opt_verify.seg.Segment} {ar ar' : Arena}
    {st st1' st2' : certcheck_mach.MState} {step : U32} {results t1 t2 : Slice U32}
    {cur cur1 cur2 : certcheck_mach.Cursor}
    (h1 : certcheck_mach.finish_barrier ar s st step results t1 cur = ok (true, ar', st1', cur1))
    (h2 : certcheck_mach.finish_barrier ar s st step results t2 cur = ok (true, ar', st2', cur2))
    (hterms : st1'.terms.val = st2'.terms.val) :
    t2.val = t1.val := by
  unfold certcheck_mach.finish_barrier at h1 h2
  obtain ⟨i, hi, h1⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h1
  obtain ⟨i', hi', h2⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h2
  obtain rfl : i' = i := Result.ok_injective (hi'.symm.trans hi)
  obtain ⟨stp, hstp, h1⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h1
  obtain ⟨stp', hstp', h2⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h2
  obtain rfl : stp' = stp := Result.ok_injective (hstp'.symm.trans hstp)
  obtain ⟨bw, hbw, h1⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h1
  obtain ⟨bw', hbw', h2⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h2
  obtain rfl : bw = bw' := Result.ok_injective (hbw.symm.trans hbw')
  cases bw with
  | false => simp at h1
  | true =>
  simp only [↓reduceIte] at h1 h2
  obtain ⟨⟨ws, k, ok1⟩, hw0, h1⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h1
  obtain ⟨⟨ws', k', ok1'⟩, hw0', h2⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h2
  have ew0 := Result.ok_injective (hw0'.symm.trans hw0)
  simp only [Prod.mk.injEq] at ew0
  obtain ⟨rfl, rfl, rfl⟩ := ew0
  cases ok1' with
  | false => simp at h1
  | true =>
  have h1' : (if k' = results.len then do
      let (o, a1, s1) ← certcheck_mach.barrier_gc_step ar st stp'.kind ws'.deref
      match o with
      | none => ok (false, a1, s1, cur)
      | some c =>
        let nc ←
          match stp'.kind with
          | opt_verify.seg.StepKind.Float => ok false
          | opt_verify.seg.StepKind.Stutter => ok false
          | opt_verify.seg.StepKind.Barrier op _ _ _ =>
            do
            let b1 ← certcheck_mach.barrier_collects op
            ok (decide ¬b1 = true)
          | opt_verify.seg.StepKind.Gc _ _ _ _ => ok false
          | opt_verify.seg.StepKind.Branch _ _ _ => ok false
          | opt_verify.seg.StepKind.Join => ok false
          | opt_verify.seg.StepKind.End => ok false
        let s2 ← if nc then certcheck_mach.name_known a1 s1 else ok s1
        let s3 ← certcheck_mach.new_epoch s2
        let vm ← certcheck_mach.barrier_mem c ws'.deref
        let v1 ← certcheck_mach.finish_barrier_loop1 s3.terms t1 0#usize
        let (a2, s4) ← certcheck_mach.finish_barrier_loop2 a1
          { s3 with flags := ssa_sym.sym.NONE, mem := vm, terms := v1, mem_facts := vm.len }
          ws' true 0#usize
        let v2 ← alloc.vec.CloneVec.clone (BuiltinClone (U32 × U32)) s4.regs
        ok (true, a2, { s4 with epoch_regs := v2 }, { cur with step := stp'.next })
    else ok (false, ar, st, cur)) = ok (true, ar', st1', cur1) := h1
  have h2' : (if k' = results.len then do
      let (o, a1, s1) ← certcheck_mach.barrier_gc_step ar st stp'.kind ws'.deref
      match o with
      | none => ok (false, a1, s1, cur)
      | some c =>
        let nc ←
          match stp'.kind with
          | opt_verify.seg.StepKind.Float => ok false
          | opt_verify.seg.StepKind.Stutter => ok false
          | opt_verify.seg.StepKind.Barrier op _ _ _ =>
            do
            let b1 ← certcheck_mach.barrier_collects op
            ok (decide ¬b1 = true)
          | opt_verify.seg.StepKind.Gc _ _ _ _ => ok false
          | opt_verify.seg.StepKind.Branch _ _ _ => ok false
          | opt_verify.seg.StepKind.Join => ok false
          | opt_verify.seg.StepKind.End => ok false
        let s2 ← if nc then certcheck_mach.name_known a1 s1 else ok s1
        let s3 ← certcheck_mach.new_epoch s2
        let vm ← certcheck_mach.barrier_mem c ws'.deref
        let v1 ← certcheck_mach.finish_barrier_loop1 s3.terms t2 0#usize
        let (a2, s4) ← certcheck_mach.finish_barrier_loop2 a1
          { s3 with flags := ssa_sym.sym.NONE, mem := vm, terms := v1, mem_facts := vm.len }
          ws' true 0#usize
        let v2 ← alloc.vec.CloneVec.clone (BuiltinClone (U32 × U32)) s4.regs
        ok (true, a2, { s4 with epoch_regs := v2 }, { cur with step := stp'.next })
    else ok (false, ar, st, cur)) = ok (true, ar', st2', cur2) := h2
  clear h1 h2
  rename' h1' => h1, h2' => h2
  by_cases hk : k' = results.len
  · simp only [hk, ↓reduceIte] at h1 h2
    obtain ⟨⟨o, a1, s1⟩, hgc, h1⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h1
    obtain ⟨⟨o', a1', s1'⟩, hgc', h2⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h2
    have egc := Result.ok_injective (hgc'.symm.trans hgc)
    simp only [Prod.mk.injEq] at egc
    obtain ⟨rfl, rfl, rfl⟩ := egc
    cases o' with
    | none => simp at h1
    | some c =>
      obtain ⟨nc, hnc, h1⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h1
      obtain ⟨nc', hnc', h2⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h2
      obtain rfl : nc = nc' := Result.ok_injective (hnc.symm.trans hnc')
      obtain ⟨s2, hs2, h1⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h1
      obtain ⟨s2', hs2', h2⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h2
      obtain rfl : s2 = s2' := Result.ok_injective (hs2.symm.trans hs2')
      obtain ⟨s3, hne, h1⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h1
      obtain ⟨s3', hne', h2⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h2
      obtain rfl : s3 = s3' := Result.ok_injective (hne.symm.trans hne')
      obtain ⟨vm, hm, h1⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h1
      obtain ⟨vm', hm', h2⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h2
      obtain rfl : vm = vm' := Result.ok_injective (hm.symm.trans hm')
      obtain ⟨vt1, hl1, h1⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h1
      obtain ⟨vt2, hl2, h2⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h2
      obtain ⟨⟨a2, s4⟩, hlp1, h1⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h1
      obtain ⟨⟨a2', s4'⟩, hlp2, h2⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h2
      obtain ⟨_, -, h1⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h1
      obtain ⟨_, -, h2⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h2
      have he1 := congrArg (fun x => x.2.2.1.terms.val) (Result.ok_injective h1)
      have he2 := congrArg (fun x => x.2.2.1.terms.val) (Result.ok_injective h2)
      dsimp only at he1 he2
      have hs3t : s3.terms = s2.terms := by
        obtain ⟨_, _, -, -, he⟩ := BeamcProofs.CertCheck.FinishBarrier.new_epoch_eq hne
        rw [he]
      have e1 : st1'.terms.val = s2.terms.val ++ t1.val := by
        rw [← he1, finish_barrier_loop2_terms hlp1, BeamcProofs.CertCheck.FinishBarrier.loop1_zero hl1, hs3t]
      have e2 : st2'.terms.val = s2.terms.val ++ t2.val := by
        rw [← he2, finish_barrier_loop2_terms hlp2, BeamcProofs.CertCheck.FinishBarrier.loop1_zero hl2, hs3t]
      exact List.append_cancel_left (e2.symm.trans (hterms.symm.trans e1))
  · simp only [if_neg hk] at h1
    exact absurd (congrArg (·.1) (Result.ok_injective h1)) (by simp)

private theorem listN_eq_of_toList {α : Type} :
    ∀ {n1 n2 : Nat} {a : Data.ListN.ListN α n1} {b : Data.ListN.ListN α n2},
      a.toList = b.toList → ∃ h : n1 = n2, h ▸ a = b
  | 0, 0, .nil, .nil, _ => ⟨rfl, rfl⟩
  | 0, _ + 1, .nil, .cons _ _, h => by simp [Data.ListN.ListN.toList] at h
  | _ + 1, 0, .cons _ _, .nil, h => by simp [Data.ListN.ListN.toList] at h
  | _ + 1, _ + 1, .cons x xs, .cons y ys, h => by
    simp only [Data.ListN.ListN.toList, List.cons.injEq] at h
    obtain ⟨rfl, ht⟩ := h
    obtain ⟨hn, hxs⟩ := listN_eq_of_toList ht
    subst hn; subst hxs; exact ⟨rfl, rfl⟩

/-- **The parts of a barrier event are determined.** -/
theorem barParts_det_pre {ar : Arena} {seg : opt_verify.seg.Segment} {st : certcheck_mach.MState}
    {ps : certcheck_mach.path_check.P} {cur cur2 cur2' : certcheck_mach.Cursor} {step : U32}
    {vals vals' res res' terms terms' : alloc.vec.Vec U32} {ar1 ar1' arB arB' : Arena}
    {stB stB' : certcheck_mach.MState}
    (h1 : BarParts ar seg st ps cur step vals ar1 res terms arB stB cur2)
    (h2 : BarParts ar seg st ps cur step vals' ar1' res' terms' arB' stB' cur2') :
    arB' = arB ∧ stB'.terms = stB.terms ∧ stB'.tags = stB.tags ∧ stB'.sizes = stB.sizes ∧
      stB'.epoch = stB.epoch := by
  obtain ⟨-, -, -, hf, i, ss, nres, t0, hi, hss, hn, h0, hv, hl, ht⟩ := h1
  obtain ⟨-, -, -, hf', i', ss', nres', t0', hi', hss', hn', h0', hv', hl', ht'⟩ := h2
  have ei : i' = i := Result.ok_injective (hi'.symm.trans hi)
  rw [ei] at hss'
  have es : ss' = ss := Result.ok_injective (hss'.symm.trans hss)
  rw [es] at hn'
  have en : nres' = nres := Result.ok_injective (hn'.symm.trans hn)
  have e0 : t0' = t0 := Result.ok_injective (h0'.symm.trans h0)
  rw [e0] at hv'
  have ev : vals' = vals := hv'.symm.trans hv
  rw [ev, en] at hl'
  have el := Result.ok_injective (hl'.symm.trans hl)
  simp only [Prod.mk.injEq] at el
  obtain ⟨rfl, rfl⟩ := el
  rw [e0] at ht'
  have et : terms' = terms := Result.ok_injective (ht'.symm.trans ht)
  obtain ⟨st1, hfb, cs, hcs⟩ := hf
  obtain ⟨st1', hfb', cs', hcs'⟩ := hf'
  rw [et] at hfb'
  have ef := Result.ok_injective (hfb'.symm.trans hfb)
  simp only [Prod.mk.injEq] at ef
  obtain ⟨_, rfl, rfl, _⟩ := ef
  rw [hcs, hcs']
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem barParts_det {ar : Arena} {seg : opt_verify.seg.Segment} {st st2 : certcheck_mach.MState}
    {ps : certcheck_mach.path_check.P} {cur cur2 cur3 : certcheck_mach.Cursor} {step : U32}
    {vals vals' res res' terms terms' : alloc.vec.Vec U32} {ar1 ar1' ar2 : Arena}
    (h1 : BarParts ar seg st ps cur step vals ar1 res terms ar2 st2 cur2)
    (h2 : BarParts ar seg st ps cur step vals' ar1' res' terms' ar2 st2 cur3) :
    vals' = vals ∧ ar1' = ar1 ∧ res' = res ∧ terms' = terms := by
  obtain ⟨-, -, -, hf, i, ss, nres, t0, hi, hss, hn, h0, hv, hl, -⟩ := h1
  obtain ⟨-, -, -, hf', i', ss', nres', t0', hi', hss', hn', h0', hv', hl', -⟩ := h2
  have ei : i' = i := Result.ok_injective (hi'.symm.trans hi)
  rw [ei] at hss'
  have es : ss' = ss := Result.ok_injective (hss'.symm.trans hss)
  rw [es] at hn'
  have en : nres' = nres := Result.ok_injective (hn'.symm.trans hn)
  have e0 : t0' = t0 := Result.ok_injective (h0'.symm.trans h0)
  rw [e0] at hv'
  have ev : vals' = vals := hv'.symm.trans hv
  rw [ev, en] at hl'
  have el := Result.ok_injective (hl'.symm.trans hl)
  simp only [Prod.mk.injEq] at el
  obtain ⟨rfl, rfl⟩ := el
  obtain ⟨st1, hf, cs, hcs⟩ := hf
  obtain ⟨st1', hf', cs', hcs'⟩ := hf'
  have hterms : st1.terms.val = st1'.terms.val := by
    have : st2.terms = st1.terms := by rw [hcs]
    have : st2.terms = st1'.terms := by rw [hcs']
    rw [← ‹st2.terms = st1.terms›, ‹st2.terms = st1'.terms›]
  have hteq : (alloc.vec.Vec.deref terms').val = (alloc.vec.Vec.deref terms).val :=
    finish_barrier_terms_det hf hf' hterms
  have ht_eq : terms' = terms := by
    rw [BeamcProofs.Ssa.deref_val, BeamcProofs.Ssa.deref_val] at hteq
    have hval : terms'.slice.list.toList = terms.slice.list.toList := by
      simpa [alloc.vec.Vec.val, Slice.val, Slice.from_val] using hteq
    cases terms; cases terms'
    rename_i s1 s2
    cases s1; cases s2
    dsimp only at hval
    obtain ⟨hn, hl⟩ := listN_eq_of_toList hval
    subst hn; subst hl
    rfl
  exact ⟨ev, rfl, rfl, ht_eq⟩

/-- `CPrem` at the event's own parts is `CPrem`. -/
theorem cPrem_of_parts {K : Nat → Prop} [DecidablePred K] {R R' : Reads} {Zn Zn' : Zones} {hv hv' : BeamcProofs.Sim.HeapView}
    {ma : BeamcProofs.SsaSym.W.Openings} {vn : Nat → Option (BeamcCore.Opt.ssa.ValType × FullVal)}
    {pin fz : Nat → Option (BitVec 64)} {lits : certcheck_word.Lits} {ar : Arena} {seg : opt_verify.seg.Segment}
    {st : certcheck_mach.MState} {ps : certcheck_mach.path_check.P} {cur : certcheck_mach.Cursor} {step : U32}
    {ar2 : Arena} {st2 : certcheck_mach.MState} {cur2 : certcheck_mach.Cursor} {P P' : WEnv → Prop}
    {mv : Nat → Option (BitVec 64)}
    {vals res terms : alloc.vec.Vec U32} {ar1 arB : Arena} {stB : certcheck_mach.MState}
    {psMid psAsp : certcheck_mach.path_check.P}
    (bp : BarParts ar seg st ps cur step vals ar1 res terms arB stB cur2)
    (hasp : certcheck_mach.path_check.apply_src_projs arB stB psMid step = ok (ar2, st2, psAsp))
    (h : (∀ t ∈ vals.val, (∃ k, ar.nodes.val[t.val]? = some (.Val k)) ∨
        ∃ k, ar.nodes.val[t.val]? = some (.Fresh k)) ∧
      (∀ x w, fz x = some w →
        (ar.nodes.val.length ≤ x ∧ x < ar1.nodes.val.length) ∨
        (∃ k, (wArena ar)[x]? = some (.Fresh k) ∧ ¬ BeamcProofs.CertCheck.Live.StateNode st x ∧
          (pin x = none ∨ ∃ r, RegHolds st2 r x) ∧
          (∀ (i : Nat) (nd : WNode), (wArena ar)[i]? = some nd →
            ∀ ch ∈ BeamcProofs.CertCheck.EvalStable.kidsW nd, ch.val ≠ x) ∧
          (∀ p ∈ lits.v.val, p.1.val ≠ x) ∧
          (∀ b o sz, 0 < sz.val → BeamcProofs.CertCheck.Region.HeapWord b o sz st → b.val ≠ x) ∧
          (∀ b o sz, 0 < sz.val → BeamcProofs.CertCheck.Region.TermWord b o sz st → b.val ≠ x) ∧
          (∀ b ∈ st.ctx_slots.val, b.val ≠ x) ∧
          ∀ y w', fz y = some w' → y < ar.nodes.val.length → y = x)) ∧
      (∀ stp, seg.steps.val[step.val]? = some stp → ∀ op imm args roots,
        stp.kind = .Barrier op imm args roots → certcheck_mach.barrier_collects op = ok true) ∧
      (∀ st1, certcheck_mach.finish_barrier ar1 seg st step (alloc.vec.Vec.deref res)
        (alloc.vec.Vec.deref terms) cur = ok (true, arB, st1, cur2) →
        (∃ cs, stB = { st1 with ctx_slots := cs }) →
        BeamcProofs.CertCheck.FinishBarrierCollect.BarGcPrem Zn Zn' R R' hv hv' ma (fun x => (fz x).or (pin x)) vn lits
          seg step ar1 st (alloc.vec.Vec.deref res) (alloc.vec.Vec.deref terms) arB st1 P P' mv ∧
        BeamcProofs.CertCheck.FinishBarrierCollect.BarPendOK K R lits seg step ar1 st (alloc.vec.Vec.deref res)
          (alloc.vec.Vec.deref terms) arB st1 ∧
        InArena (arB, stB) ∧
        (∀ cs, stB = { st1 with ctx_slots := cs } →
          ∀ E ρ φ, BeamcProofs.CertCheck.Coh.Coh Zn' R' arB st1 E ρ φ →
          ∀ (b : U32) (k : I64) (w : U8), 0 < w.val →
            certcheck_mach.cursor_region_of { st1 with ctx_slots := cs } b k w = ok certcheck_mach.RG_CURSOR →
            (ρ b.val + k.bv).toNat + w.val ≤ 2 ^ 64 ∧ Zn'.cursor (ρ b.val + k.bv).toNat w.val))) :
    CPrem (Zn := Zn) (hv := hv) K R R' Zn' hv' ma vn pin fz lits ar seg st ps cur step ar2 st2 cur2 P P' mv := by
  intro vals' ar1' res' terms' arB' stB' psMid' psAsp' bp' hpw0' hasp'
  obtain ⟨-, -, ⟨_, _, _, hst2A⟩, -⟩ := BeamcProofs.CertCheck.CutWalk.apply_src_projs_fields hasp
  obtain ⟨-, -, ⟨_, _, _, hst2A'⟩, -⟩ := BeamcProofs.CertCheck.CutWalk.apply_src_projs_fields hasp'
  have hdet : vals' = vals ∧ ar1' = ar1 ∧ res' = res ∧ terms' = terms ∧ arB' = arB ∧ stB' = stB := by
    obtain ⟨-, -, -, ⟨st1, hf, cs, rfl⟩, i, ss, nres, t0, hi, hss, hn, h0, hv, hl, ht⟩ := bp
    obtain ⟨-, -, -, ⟨st1', hf', cs', rfl⟩, i', ss', nres', t0', hi', hss', hn', h0', hv', hl', ht'⟩ := bp'
    have ei : i' = i := Result.ok_injective (hi'.symm.trans hi)
    rw [ei] at hss'
    have es : ss' = ss := Result.ok_injective (hss'.symm.trans hss)
    rw [es] at hn'
    have en : nres' = nres := Result.ok_injective (hn'.symm.trans hn)
    have e0 : t0' = t0 := Result.ok_injective (h0'.symm.trans h0)
    rw [e0] at hv' ht'
    have ev : vals' = vals := hv'.symm.trans hv
    rw [ev, en] at hl'
    have el := Result.ok_injective (hl'.symm.trans hl)
    simp only [Prod.mk.injEq] at el
    rw [el.1, el.2] at ht'
    have et : terms' = terms := Result.ok_injective (ht'.symm.trans ht)
    rw [el.1, el.2, et] at hf'
    have ef := Result.ok_injective (hf'.symm.trans hf)
    simp only [Prod.mk.injEq] at ef
    have hcs_eq : cs' = cs := by
      have h1 : st2.ctx_slots = cs := by rw [hst2A]
      have h2 : st2.ctx_slots = cs' := by rw [hst2A']
      exact h2.symm.trans h1
    refine ⟨ev, el.1, el.2, et, ef.2.1, ?_⟩
    rw [ef.2.2.1, hcs_eq]
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := hdet
  subst e1 e2 e3 e4 e5 e6
  exact h

/-! ## The pending results -/

/-- A pending result is a value's leaf already in the smaller arena. -/
theorem valAt_back {a b : Arena} (pre : a.nodes.val <+: b.nodes.val) {ps : certcheck_mach.path_check.P}
    (rv : ResVal ps a) {x k : Nat} (hp : Pend ps x) (h : ValAt b x k) : ValAt a x k := by
  obtain ⟨e, he, -, u, hu, rfl⟩ := hp
  obtain ⟨m, hm, hk⟩ := h
  rcases rv e he u hu with ⟨n, hn⟩ | ⟨n, hn⟩
  · have e1 := (prefix_getElem? pre hn).symm.trans hm
    simp only [Option.some.injEq, BeamcCore.Opt.ssa_sym.sym.Node.Val.injEq] at e1
    exact ⟨n, hn, by rw [e1]; exact hk⟩
  · have e1 := (prefix_getElem? pre hn).symm.trans hm
    simp at e1

/-- **What the source's half says of the pending results**, at the target walk's arena: the prophecy's values. -/
theorem pendVal_of_src (R : Reads) (gcG : GcGrows) {X : CutCtx World} {c : Nat} {σs : State World} {pi ci : Usize}
    {ar0 : Arena} {w0 : U64} {i : Nat} {y : WState} {psT : certcheck_mach.path_check.P} {lits : certcheck_word.Lits}
    (hA : Accepted X pi ci ar0 w0) (ht : TgtAt X pi ci ar0 w0 i y psT lits) (hy : y.2.2.2.2 = true)
    {vn : Nat → Option (BeamcCore.Opt.ssa.ValType × FullVal)} {pw : Rets} {ep : Nat} {rv : U32 → FullVal → Prop}
    (src : SrcPart X c σs pi ci ar0 w0 psT vn pw ep rv) (rvl : ResVal psT y.1) :
    ∃ Es, PendVal pw y.1 psT vn Es := by
  obtain ⟨_, _, arS0, psS0, wS0, _, _, _, _, hs, -⟩ := src_walk_of_accepted hA
  obtain ⟨_, _, _, _, _, _, _, _, run, -, preE, -, h0⟩ := tgt_rest R ht hy hs
  have pre0 : y.1.nodes.val <+: arS0.nodes.val :=
    (rtg_grow R gcG run (.inr fun k hk => by cases hk)).trans preE
  have back : ∀ {arS : Arena} {Es : Env}, y.1.nodes.val <+: arS.nodes.val → PendVal pw arS psT vn Es →
      PendVal pw y.1 psT vn Es := fun pre pv x hp => by
    rcases pv x hp with ⟨j, hj⟩ | ⟨k, hv, h1, h2⟩
    · left
      obtain ⟨e, he, -, u, hu, rfl⟩ := hp
      rcases rvl e he u hu with ⟨n, hn⟩ | ⟨j', hj'⟩
      · have e1 := (prefix_getElem? pre hn).symm.trans hj; simp at e1
      · exact ⟨j', hj'⟩
    · right
      exact ⟨k, valAt_back pre rvl hp hv, h1, h2⟩
  rcases src arS0 psS0 wS0 hs with ⟨_, _, arS, _, Es, _, -, sy, -, -, -, -, -, -, -, -, -, pv, -⟩ |
    ⟨_, _, _, _, arS, _, _, _, _, _, _, _, Es, -, -, -, -, -, -, -, -, preS, -, -, -, -, -, -, -, -, pv, -, -⟩
  · exact ⟨Es, back (pre0.trans (src_sync_arena hA hs sy h0).2.1) pv⟩
  · exact ⟨Es, back (pre0.trans preS) pv⟩

/-- **A node a register holds only after the barrier is one of its results.** -/
theorem written_result (R : Reads) {s : opt_verify.seg.Segment} {ar ar2 : Arena} {st st2 : certcheck_mach.MState}
    {ps ps1 : certcheck_mach.path_check.P} {cur cur2 : certcheck_mach.Cursor} {step op imm args}
    (h : certcheck_mach.path_check.tgt_event ar s st ps cur (.Barrier step op imm args) =
      ok ((opt_verify.VALID, none), ar2, st2, ps1, cur2)) (gr : ar.nodes.val <+: ar2.nodes.val) (fa2 : Facts ar2)
    (ba : Below (ar, st)) {r : Nat} {x : U32} (hold : ¬ RegHolds st r x.val) (hx : x.val < ar.nodes.val.length)
    (hr : RegHolds st2 r x.val) :
    ∃ bar, ps1.bars.val[ps.bars.val.length]? = some bar ∧ x ∈ bar.results.val := by
  obtain ⟨vals, ar1, res, terms, -, l1, hfin, hb⟩ := BeamcProofs.CertCheck.RetWord.barrier_finish h
  obtain ⟨arB, st1, hfin, pB2, oB2, cs, ts, tg, sz, hst2A⟩ := hfin
  obtain ⟨stp, ws, c, arA, stA, stN, v, st3, run⟩ :=
    BeamcProofs.CertCheck.FinishBarrierRun.finish_barrier_spec1 hfin
      fun _ _ _ _ _ _ h => BeamcProofs.CertCheck.BarrierSorted.barrierGc_sorted R h ba.1
  have ba1 : Below (ar1, st) :=
    ⟨ba.1, fun r x h => lt_of_lt_of_le (ba.2.1 r x h) l1.1.length_le,
      ba.2.2.imp id fun hf => lt_of_lt_of_le hf l1.1.length_le⟩
  have noB : arB.overflow = false := BeamcProofs.CertCheck.LiveWalk.ovf_of_grows ⟨pB2, oB2⟩ fa2.2.2.1
  have hrB : RegHolds st1 r x.val := by simpa [RegHolds, hst2A] using hr
  obtain ⟨j, hj, -, hw⟩ := BeamcProofs.CertCheck.RetWord.written_old R run noB ba1 hold
    (lt_of_lt_of_le hx l1.1.length_le) hrB
  have wlen : ws.val.length = stp.writes.val.length := run.2.2.2.2.2.2.1
  have hne : ws.val[j].val ≠ ssa_sym.sym.NONE := by
    intro he
    rw [hw] at he
    have h1 : x.val = 4294967295 := by rw [he]; exact BeamcProofs.CertCheck.Coh.none_val
    have h2 := gr.length_le
    have h3 := fa2.2.2.2.1
    omega
  have hm := (run.2.2.2.2.2.2.2.1 j hj (wlen ▸ hj)).2.2 hne
  rw [hw, BeamcProofs.Ssa.deref_val] at hm
  exact ⟨{ step, op, imm, args, results := res, epoch := st.epoch },
    by rw [hb, List.getElem?_append_right le_rfl]; simp, hm⟩
/-! ## The machine's half -/

/-- **What the machine did across a call**, at the checker's states (BAR-TGT's machine half): the walk's zones `Zn`
become `Zn'`; the registers the call does not write keep their words, the entry words' homes hold `eC'`; and one
function `g` moves every root's word. `P` is the walk's environment before. -/
structure BarMach (X : CutCtx World) (σt σt' : BeamcProofs.Sim.MachEv.State World) (R R' : Reads)
    (eC' : Nat → BitVec 64) (P : WEnv → Prop) (ro : Slice opt_verify.seg.Loc) (stp : opt_verify.seg.SymStep)
    (ar : Arena)
    (st st2 : certcheck_mach.MState) (Zn Zn' : Zones) : Prop where
  zones : ZonesIn X.mabi σt' Zn'
  stack : Zn'.stack = Zn.stack
  ctx : Zn'.ctx = Zn.ctx
  heap : ∀ a x, (heapView X.arch X.prog σt').stable a = some x → a + 8 ≤ 2 ^ 64 ∧ Zn'.heap a 8
  saved : ∀ (ws : alloc.vec.Vec SegWrite) (sv : alloc.vec.Vec opt_verify.seg.Loc) (arB : Arena)
      (stB : certcheck_mach.MState),
    certcheck_mach.unwritten_regs st (alloc.vec.Vec.deref ws) = ok sv →
    (∀ w ∈ stp.writes.val, ∃ w' ∈ ws.val, w'.loc = w.loc) → ar.nodes.val <+: arB.nodes.val → Facts arB →
    HomesTab X.abi.csr_slots.val (arB, stB) → CsrHomesHeld BeamcProofs.Sim.MachEv.Arch.x86 arB stB true →
    SavedKeep R R' ro (alloc.vec.Vec.deref sv) arB stB ∧
      CsrSite Zn R R' eC' true (alloc.vec.Vec.deref sv) arB stB st2 P
  move : ∃ g : BitVec 64 → BitVec 64, (∀ w, w &&& 3#64 = 3#64 → g w = w) ∧
    (∀ r : U32, certcheck_mach.loc_in ro (.Reg r) = ok true →
      ((R.reg r.val &&& 3#64 = 3#64 ∨ ∃ v, FullRepr (heapView X.arch X.prog σt) (R.reg r.val) v) →
        R'.reg r.val = g (R.reg r.val)) ∧
      ∀ v, FullRepr (heapView X.arch X.prog σt) (R.reg r.val) v →
        FullRepr (heapView X.arch X.prog σt') (R'.reg r.val) v) ∧
    ∀ (arB : Arena) (stB : certcheck_mach.MState) E ρ φ, ar.nodes.val <+: arB.nodes.val → Facts arB →
      Coh Zn R arB stB E ρ φ → P E → ∀ ad w, opt_verify.seg.Loc.Mem ad w ∈ ro.val →
      ((R.mem.read64 (evalC (wArena arB) E ρ R ad.val) &&& 3#64 = 3#64 ∨
          ∃ v, FullRepr (heapView X.arch X.prog σt) (R.mem.read64 (evalC (wArena arB) E ρ R ad.val)) v) →
        R'.mem.read64 (evalC (wArena arB) E ρ R ad.val) = g (R.mem.read64 (evalC (wArena arB) E ρ R ad.val))) ∧
      ∀ v, FullRepr (heapView X.arch X.prog σt) (R.mem.read64 (evalC (wArena arB) E ρ R ad.val)) v →
        FullRepr (heapView X.arch X.prog σt') (R'.mem.read64 (evalC (wArena arB) E ρ R ad.val)) v
  cursor : ∀ (arB : Arena) (stB : certcheck_mach.MState) E ρ φ g (res : Slice U32),
    ar.nodes.val <+: arB.nodes.val → Facts arB → Coh Zn R arB stB E ρ φ → P E →
    ∀ (b : U32) (k : I64) (w : U8), 0 < w.val →
      w = 8#u8 → certcheck_mach.cursor_offset_ok k = ok true →
      b ∈ stB.ctx_slots.val → b.val < arB.nodes.val.length →
      (BeamcProofs.CertCheck.GcMachBarrier.barW (wArena arB) E g ρ R' res st2 b.val + k.bv).toNat + w.val ≤ 2 ^ 64 ∧
      Zn'.cursor (BeamcProofs.CertCheck.GcMachBarrier.barW (wArena arB) E g ρ R' res st2 b.val + k.bv).toNat w.val
  cursorPost : ∀ (ar2' : Arena) (st1' : certcheck_mach.MState) E ρ φ,
    Coh Zn' R' ar2' st1' E ρ φ →
    ∀ (b : U32) (k : I64) (w : U8), 0 < w.val → certcheck_mach.cursor_region_of st1' b k w = ok certcheck_mach.RG_CURSOR →
      b ∈ st2.ctx_slots.val → b.val < ar2'.nodes.val.length →
      (ρ b.val + k.bv).toNat + w.val ≤ 2 ^ 64 ∧ Zn'.cursor (ρ b.val + k.bv).toNat w.val
  slotStack : ∀ (arB : Arena) (stB : certcheck_mach.MState) E ρ φ, ar.nodes.val <+: arB.nodes.val → Facts arB →
    Coh Zn R arB stB E ρ φ → P E → ∀ ad, opt_verify.seg.Loc.Mem ad 8#u8 ∈ ro.val →
    (evalC (wArena arB) E ρ R ad.val).toNat + 8 ≤ 2 ^ 64 ∧
      Zn.stack (evalC (wArena arB) E ρ R ad.val).toNat 8

set_option maxHeartbeats 3000000 in
/-- **`BarSite` at a collecting barrier**, from the machine's half (`M`) and what the walk knows at the boundary's base
`(arB, stB)`. -/
theorem barSite_of {X : CutCtx World} {eC eC' : Nat → BitVec 64} {pin : EntryPin}
    {ma : BeamcProofs.SsaSym.W.Openings} {Zn Zn' : Zones} {npin npin' pinF : Nat → Option (BitVec 64)}
    {y : WState} {psT ps' : certcheck_mach.path_check.P} {σt σt' : BeamcProofs.Sim.MachEv.State World} {R R' : Reads}
    {vn : Nat → Option (BeamcCore.Opt.ssa.ValType × FullVal)} {lits : certcheck_word.Lits}
    {s : opt_verify.seg.Segment} {ar ar1 arB0 ar2 : Arena} {st st1 stB0 st2 : certcheck_mach.MState}
    {cur cur2 cur3 : certcheck_mach.Cursor} {step op imm args} {ro : Slice opt_verify.seg.Loc}
    (hte : certcheck_mach.path_check.tgt_event ar s st psT cur (.Barrier step op imm args) =
      ok ((opt_verify.VALID, none), ar2, st2, ps', cur2))
    (hcol : certcheck_mach.barrier_collects op = ok true) {vals res terms : alloc.vec.Vec U32}
    (bp : BarParts ar s st psT cur step vals ar1 res terms arB0 stB0 cur3) {stp : opt_verify.seg.SymStep}
    {ws : alloc.vec.Vec SegWrite} {c : alloc.vec.Vec (U32 × U8 × U32)} {arA arB : Arena}
    {stA stB stN st3 : certcheck_mach.MState} {v : alloc.vec.Vec U32} {sv : alloc.vec.Vec opt_verify.seg.Loc}
    (run : FinishRun s ar1 st step (alloc.vec.Vec.deref res) (alloc.vec.Vec.deref terms) arB0 st1 stp ws c arA stA stN v
      st3)
    (hcs : ∃ cs, stB0 = { st1 with ctx_slots := cs })
    (out : BoundaryOut R lits ar1 st ro (alloc.vec.Vec.deref sv) true c true arB stB arA stA)
    (hsv : certcheck_mach.unwritten_regs st (alloc.vec.Vec.deref ws) = ok sv)
    (g2 : ar.nodes.val <+: arB0.nodes.val) (preB : ar.nodes.val <+: arB.nodes.val) (faA : Facts arA) (faB : Facts arB)
    (no2 : arB0.overflow = false) (s8 : Slots8 ro)
    (slotTree : ∀ ad w, opt_verify.seg.Loc.Mem ad w ∈ ro.val →
      MachTree (wArena arB) ad.val ∧ isFlagsLeaf ((wArena arB)[ad.val]?) = false)
    (unb : ∀ i w, (wArena arB)[i]? = some w → unbVal (ubS stB) w = true → ∀ x, vn i ≠ some (.Term, x))
    (valsVal : ∀ t ∈ vals.val, (∃ k, ar.nodes.val[t.val]? = some (.Val k)) ∨
      ∃ k, ar.nodes.val[t.val]? = some (.Fresh k))
    (resHeld : ∀ t ∈ res.val, ∃ p, Has (wArena arB) stB0 p t.val) (hep : y.2.1.epoch = st.epoch)
    (preY : y.1.nodes.val <+: ar.nodes.val) (al : AliveIn y.1 psT y.2.1.epoch)
    (hval_back : ∀ u, BeamcProofs.CertCheck.Walk.AliveVal ar2 ps' st2.epoch u →
      BeamcProofs.CertCheck.Walk.AliveVal arB0 ps' stB0.epoch u)
    (hst2_eq : st2.regs = stB0.regs ∧ st2.mem = stB0.mem ∧ st2.unboxed = stB0.unboxed ∧
      st2.epoch = stB0.epoch ∧ st2.ctx_slots = stB0.ctx_slots)
    (off : BeamcProofs.Sim.MachEv.OffInMem X.prog σt') (memOpen : ma.Opens st2.epoch.val σt'.m.mem (heapView X.arch X.prog σt'))
    (sees : (heapView X.arch X.prog σt').Sees X.prog.literals)
    (known : ∀ E, CutEnvV X eC pin ma Zn npin y psT E →
      ViewFacts X.f Zn' npin' ar2 st2 (heapView X.arch X.prog σt'))
    (laneA : ∀ E, CutEnvV X eC pin ma Zn npin y psT E → E.valNode = vn → TermLane arA ro stA.regs.val c.val vn)
    (resV : ∀ t ∈ res.val, ((wArena arB)[t.val]?.any isValueNode) = true → ¬ StateNode stB t.val)
    (tsub : ∀ t ∈ terms.val, t ∈ res.val)
    (newT : ∀ t ∈ terms.val, (∃ k, ar1.nodes.val[t.val]? = some (.Val k)) ∨ ar.nodes.val.length ≤ t.val)
    (nf : NodeFacts ar st vn)
    (resPend : ∀ p, ∀ y ∈ res.val, Has (wArena arB) stB0 p y.val → ∀ k, (wArena arB)[y.val]? = some (.Val k) →
      ∃ t x, vn y.val = some (t, x) ∧ LaneRepr (heapView X.arch X.prog σt') t (p.word pin.ctx R') x)
    (tab : HomesTab X.abi.csr_slots.val (arB, stB))
    (held : CsrHomesHeld BeamcProofs.Sim.MachEv.Arch.x86 arB stB true)
    (M : BarMach X σt σt' R R' eC' (CutEnvV X eC pin ma Zn npin y psT) ro stp ar st st2 Zn Zn')
    (hcolB : ∃ op imm args roots, stp.kind = .Barrier op imm args roots ∧
      certcheck_mach.barrier_collects op = ok true)
    (hMv : ∀ m ∈ stB.moved.val, m.1.val ≤ stB.epoch.val)
    (ev : certcheck_mach.Ev) (b : Bool) :
    BarSite Zn Zn' R R' (heapView X.arch X.prog σt) (heapView X.arch X.prog σt') pinF vn ro (alloc.vec.Vec.deref sv)
      (alloc.vec.Vec.deref res) arB stB st1 eC' (CutEnvV X eC pin ma Zn npin y psT)
      (CutEnvV X eC' pin ma Zn' npin' (ar2, st2, cur2, ev, b) ps') := by
  have dm : ∀ {t : U32}, t ∈ (alloc.vec.Vec.deref res).val → t ∈ res.val := fun h => by
    rwa [BeamcProofs.Ssa.deref_val] at h
  have dt : ∀ {t : U32}, t ∈ (alloc.vec.Vec.deref terms).val → t ∈ terms.val := fun h => by
    rwa [BeamcProofs.Ssa.deref_val] at h
  obtain ⟨stepB, -, -, -, -, eterms, etags, esizes, -⟩ := barrier_base run out hcolB
  have wlen : ws.val.length = stp.writes.val.length := run.2.2.2.2.2.2.1
  have locs : ∀ w ∈ stp.writes.val, ∃ w' ∈ ws.val, w'.loc = w.loc := fun w hw => by
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hw
    exact ⟨ws.val[j]'(wlen ▸ hj), List.getElem_mem _, (run.2.2.2.2.2.2.2.1 j (wlen ▸ hj) hj).1⟩
  obtain ⟨keptReg, csr⟩ := M.saved ws sv arB stB hsv locs preB faB tab held
  obtain ⟨cs', hcs'⟩ := hcs
  have hhasB : Has (wArena arB) stB0 = Has (wArena arB) st1 := by
    funext p y; rw [hcs']; cases p <;> rfl
  have hhasB2 : Has (wArena arB) st2 = Has (wArena arB) st1 := by
    funext p y; unfold Has RegHolds; simp only [hst2_eq.1, hst2_eq.2.1, hcs']; cases p <;> trivial
  refine ⟨?_, keptReg, ⟨csr.reg, fun E ρ φ hc hE e he => csr.home E ρ φ hc hE e (by rw [hst2_eq.2.1, hcs']; exact he)⟩, M.stack, M.ctx⟩
  intro E ρ φ hc hE _ hvn cv le
  obtain ⟨g, gi, gr, gs⟩ := M.move
  have reg : ∀ r : U32, certcheck_mach.loc_in ro (.Reg r) = ok true →
      ((R.reg r.val &&& 3#64 = 3#64 ∨ ∃ v, FullRepr E.view (R.reg r.val) v) → R'.reg r.val = g (R.reg r.val)) ∧
      ∀ v, FullRepr E.view (R.reg r.val) v → FullRepr (heapView X.arch X.prog σt') (R'.reg r.val) v :=
    fun r hr => ⟨fun h => (gr r hr).1 (h.imp id fun ⟨v, hv⟩ => ⟨v, hv.mono le⟩), fun v hv => (gr r hr).2 v (hv.mono le)⟩
  have slot : ∀ ad w, opt_verify.seg.Loc.Mem ad w ∈ ro.val →
      ((R.mem.read64 (evalC (wArena arB) E ρ R ad.val) &&& 3#64 = 3#64 ∨
          ∃ v, FullRepr E.view (R.mem.read64 (evalC (wArena arB) E ρ R ad.val)) v) →
        R'.mem.read64 (evalC (wArena arB) E ρ R ad.val) = g (R.mem.read64 (evalC (wArena arB) E ρ R ad.val))) ∧
      ∀ v, FullRepr E.view (R.mem.read64 (evalC (wArena arB) E ρ R ad.val)) v →
        FullRepr (heapView X.arch X.prog σt') (R'.mem.read64 (evalC (wArena arB) E ρ R ad.val)) v := fun ad w hm => by
    have h := gs arB stB E ρ φ preB faB hc hE ad w hm
    exact ⟨fun h1 => h.1 (h1.imp id fun ⟨v, hv⟩ => ⟨v, hv.mono le⟩), fun v hv => h.2 v (hv.mono le)⟩
  have nt : UnbLane arB stB E := fun i w hw hu ht => by
    obtain ⟨-, x, hx⟩ := ht
    rw [hvn] at hx
    exact unb i w hw hu x hx
  have nfB : NodeFacts arB stB vn :=
    nf.keep (.of_eq (BeamcProofs.CertCheck.TagsWalk.step_facts stepB).1) preB
  have hz := BeamcProofs.CertCheck.HeapZoneOf.heapZone_of_boundary (Zn' := Zn') (R' := R')
    (hv' := heapView X.arch X.prog σt') (st' := st1) (g := g) out
    (fun t ht => by
      rw [eterms] at ht
      rcases List.mem_append.mp ht with h | h
      · exact .inl h
      · exact .inr (resV t (tsub t (dt h))))
    (fun e he => by rwa [etags] at he) (fun e he => by rwa [esizes] at he) s8 slotTree faA.2.2.1 faA.2.2.2.1 faA.1 hc cv
    (by rw [hvn]; exact laneA E hE hvn) gi
    (fun r hr v hv => ⟨(reg r hr).1 (.inr ⟨v, hv⟩), (reg r hr).2 v hv⟩)
    (fun ad w hm v hv => ⟨(slot ad w hm).1 (.inr ⟨v, hv⟩), (slot ad w hm).2 v hv⟩) M.heap
    (fun e he ha x hx => (nfB.val e.1 x ha (by rw [hvn] at hx; exact hx)).1 e he rfl)
    (fun e he ha x hx => (nfB.val e.1 x ha (by rw [hvn] at hx; exact hx)).2 e he rfl)
  refine ⟨g, heapView X.arch X.prog σt', rfl,
    by
      have hce := AliveOpen.cutEnvV_barrier (csrW := eC') (ev := ev) (b := b) hE hte hcol bp run ⟨cs', hcs'⟩ out no2 s8 slotTree hc nt valsVal resHeld hep preY
        g2 al hval_back (BeamcProofs.Sim.HeapView.Le.refl _) off memOpen sees (known E hE)
      have he1 : st2.epoch.val = st1.epoch.val := by rw [hst2_eq.2.2.2.1, hcs']
      have he1' : stB0.epoch.val = st1.epoch.val := by rw [hcs']
      have hl1 : BarLive R ro (alloc.vec.Vec.deref res) arB stB0 E ρ =
          BarLive R ro (alloc.vec.Vec.deref res) arB st1 E ρ := by
        funext u; unfold BeamcProofs.CertCheck.GcMachBarrier.BarLive; rw [hhasB]
      rw [he1, hl1] at hce
      exact hce,
    gi, fun r hr => ⟨(reg r hr).1, (gr r hr).2⟩,
    fun ad w hm => ⟨(slot ad w hm).1, (gs arB stB E ρ φ preB faB hc hE ad w hm).2⟩, fun w v h hr => BeamcProofs.CertCheck.SegprodGcSite.FullRepr.imm h hr,
    BeamcProofs.CertCheck.BarZone.zone_of_heapZone (R' := R') run out nf.tagsIn (fun t ht => newT t (dt ht))
      (fun t ht hn => resV t (dm ht) hn.1)
      (hz (by
        have hm1 := (TagsWalk.step_facts stepB).2.1
        have he1 := stepB.2.2.2.2.1
        rwa [← hm1, ← he1]))
      hcolB hMv no2,
    fun b k w hw hcr hmem hb => by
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
      have h := M.cursor arB stB E ρ φ g (alloc.vec.Vec.deref res) preB faB hc hE b k w hw hw8 hk hmem hb
      have hbw : BeamcProofs.CertCheck.GcMachBarrier.barW (wArena arB) E g ρ R' (alloc.vec.Vec.deref res) st2 =
          BeamcProofs.CertCheck.GcMachBarrier.barW (wArena arB) E g ρ R' (alloc.vec.Vec.deref res) st1 := by
        funext i
        unfold BeamcProofs.CertCheck.GcMachBarrier.barW BeamcProofs.CertCheck.GcMachBarrier.ResT
          BeamcProofs.CertCheck.GcMachBarrier.retW
        rw [hhasB2]
      rw [hbw] at h
      exact h, M.heap, ?_⟩
  intro p t ht hp k hk
  rw [show E.ctx = pin.ctx from hE.1.1.2.2]
  exact resPend p t (dm ht) (by rw [hcs']; exact hp) k hk

/-! ## The event -/

/-- **A barrier's step is new to the walk** (BAR-STEP-ONCE), and the results the pairing gives it are distinct. -/
theorem bar_once (R : Reads) (gcG : GcGrows) {X : CutCtx World} {pi ci : Usize} {ar0 : Arena} {w0 : U64} {tr : List (Nat × Nat)}
    (ct : PathTrace X pi ci tr) (hpc : pi.val < X.cert.cut.paths.val.length) (hsg : ci.val < X.segs.val.length)
    {i : Nat} {y : WState} {psT : certcheck_mach.path_check.P} {lits : certcheck_word.Lits}
    (ht : TgtAt X pi ci ar0 w0 i y psT lits) {ar : Arena} {st : certcheck_mach.MState} {cur : certcheck_mach.Cursor}
    {step op imm args}
    (hi : Iter X.segs.val[ci.val] (alloc.vec.Vec.deref X.cert.cut.paths.val[pi.val].g_arms) y
      (ar, st, cur, .Barrier step op imm args, false))
    {arC : Arena} (chk : opt_verify.seg.check_segment arC X.segs.val[ci.val] = ok true)
    (noY : y.1.overflow = false) {vals : alloc.vec.Vec U32}
    (vals0 : vals.val = [] ∨ ∃ e ∈ psT.bar_res.val, e.1 = step ∧ e.2 = vals) :
    (∀ b ∈ psT.bars.val, b.step ≠ step) ∧ vals.val.Nodup := by
  have hr := BeamcProofs.RouteB.Checker.Walk.iter_running hi
  unfold TgtAt at ht
  obtain ⟨_, _, _, w1, ar3, st0, stM, env, rd, ar4, br, bf, trs, sp0, ar4s, st2s, ps0, al, -, -, hpr, -, hsm, -, -, hasp, hw⟩ := ht
  obtain ⟨_, _, crun⟩ := ct
  have c0 : CurRun X.segs.val[ci.val] (alloc.vec.Vec.deref X.cert.cut.paths.val[pi.val].g_arms)
      { step := 0#u32, choice := 0#u32 } tr := by
    unfold CurRun
    simpa [BeamcProofs.Ssa.deref_val] using crun
  obtain ⟨-, ovf4s, -, ⟨_, hps⟩⟩ := BeamcProofs.CertCheck.CutWalk.apply_src_projs_fields hasp
  have no4s : ar4s.overflow = false := BeamcProofs.CertCheck.LiveWalk.ovf_of_grows
    (walkRun_grow R gcG (barGrows gcG) hw (.inl hr)) noY
  have no4 : ar4.overflow = false := by
    cases e : ar4.overflow
    · rfl
    · have := ovf4s e; rw [this] at no4s; cases no4s
  have hw_nd : vals.val.Nodup := by
    rcases vals0 with h0 | ⟨e, he, -, rfl⟩
    · rw [h0]; exact List.nodup_nil
    · rw [BeamcProofs.CertCheck.ResVal.walkRun_barRes hw] at he
      rw [hps] at he
      exact BeamcProofs.CertCheck.PairedVal.paired_results_nodup hpr no4 e he
  exact ⟨BeamcProofs.CertCheck.BarStepOnce.barStep_once
      (BeamcProofs.CertCheck.BarStepOnce.segFwd_of_check_segment chk) (WalkRun.iter hw hi) rfl c0 (by rw [hps]; rfl),
    hw_nd⟩

/-- **What a paired result means after the call** (BAR-RES-REPR), at the prophecy the run's (`pwOf`): the value the
register it is in represents, or at a call that raised the raw word (`excVn`). -/
theorem ret_repr {X : CutCtx World} {pi ci : Usize} {ar0 : Arena} {w0 : U64} {i : Nat} {y : WState}
    {psT : certcheck_mach.path_check.P} {lits : certcheck_word.Lits} (ht : TgtAt X pi ci ar0 w0 i y psT lits)
    (hpc : pi.val < X.cert.cut.paths.val.length) (hsg : ci.val < X.segs.val.length)
    {ar ar1 ar2 : Arena} {st st2 : certcheck_mach.MState} {cur cur2 : certcheck_mach.Cursor}
    {ps' : certcheck_mach.path_check.P} {step op imm args}
    (hi : Iter X.segs.val[ci.val] (alloc.vec.Vec.deref X.cert.cut.paths.val[pi.val].g_arms) y
      (ar, st, cur, .Barrier step op imm args, false))
    (hte : certcheck_mach.path_check.tgt_event ar X.segs.val[ci.val] st psT cur (.Barrier step op imm args) =
      ok ((opt_verify.VALID, none), ar2, st2, ps', cur2)) (fa : Facts ar) (fa1 : Facts ar1) (fa2 : Facts ar2)
    (uq2 : ValUniq ar2) (preY : y.1.nodes.val <+: ar.nodes.val)
    {hv' : BeamcProofs.Sim.HeapView} {R' : Reads} {RR : Arena → U64 → Nat → Reads}
    {H : Nat → BeamcProofs.Sim.HeapView} (hRR : RR ar0 w0 (i + 1) = R') (hH : H (i + 1) = hv')
    {stp : opt_verify.seg.SymStep} {rets : List U32} (onlyR : OnlyRets rets stp.writes.val)
    (retW : ∀ q ∈ rets, (∃ v, LaneRepr hv' .Term (R'.reg q.val) v) ∨
      (R'.reg q.val = BeamcProofs.Sim.MachEv.theNonValue ∧ ResNamed ar psT ps' step))
    (resTy : ∀ bar, ps'.bars.val[psT.bars.val.length]? = some bar → ∀ r ∈ bar.results.val, ∀ u,
      ar.nodes.val[r.val]? = some (.Val u) → X.f.val_types.val[u.val]? = some .Term)
    (hnot11 : ∀ bar, ps'.bars.val[psT.bars.val.length]? = some bar →
      ¬ (bar.op = certcheck_mach.path_check.B_PRIM ∧ bar.imm.val[0]? = some 11#u64))
    {vn : Nat → Option (BeamcCore.Opt.ssa.ValType × FullVal)} {npin : Nat → Option (BitVec 64)} {Es : Env}
    (pv : PendVal (pwOf X RR H ci pi ar0 w0) ar psT vn Es)
    (pp : PendPinned (pwOf X RR H ci pi ar0 w0).word y.1 psT npin) (ba : Below (ar, st))
    (pf : PendFree psT psT.lits (ar, st)) (pf2 : PendFree ps' ps'.lits (ar2, st2))
    {vals res terms : alloc.vec.Vec U32} (vals0 : vals.val = [] ∨ ∃ e ∈ psT.bar_res.val, e.1 = step ∧ e.2 = vals)
    (l1 : BeamcProofs.CertCheck.TgtBarrier.L1Inv ar vals.val ar1 res.val) (once : ∀ b ∈ psT.bars.val, b.step ≠ step)
    {ws : alloc.vec.Vec SegWrite} {cc : alloc.vec.Vec (U32 × U8 × U32)} {arA : Arena}
    {stA stN st3 : certcheck_mach.MState} {v : alloc.vec.Vec U32} (R : Reads)
    (run : FinishRun X.segs.val[ci.val] ar1 st step (alloc.vec.Vec.deref res) (alloc.vec.Vec.deref terms) ar2 st2 stp
      ws cc arA stA stN v st3)
    {bar : certcheck_mach.path_check.Bar} (hbar : ps'.bars.val[psT.bars.val.length]? = some bar)
    (hbr : bar.results = res) :
    ∀ e ∈ st2.regs.val, e.2 ∈ res.val → (∃ k, ar1.nodes.val[e.2.val]? = some (.Val k)) →
      ∃ t x, excVn psT ps' npin vn e.2.val = some (t, x) ∧ LaneRepr hv' t (R'.reg e.1.val) x := by
  have ba1 : Below (ar1, st) :=
    ⟨ba.1, fun r x h => lt_of_lt_of_le (ba.2.1 r x h) l1.1.length_le,
      ba.2.2.imp id fun hf => lt_of_lt_of_le hf l1.1.length_le⟩
  have pre1 : ar.nodes.val <+: ar1.nodes.val := l1.1
  intro e he hm ⟨k, hkB⟩
  rcases l1.2.2.2 e.2 hm with hin | hnew
  · have hp : Pend psT e.2.val := by
      rcases vals0 with h0 | ⟨e', he', hes, rfl⟩
      · rw [h0] at hin; cases hin
      · exact ⟨e', he', fun b hb hbs => once b hb (hbs.trans hes), e.2, hin, rfl⟩
    have hrx : RegHolds st2 e.1.val e.2.val := ⟨e, he, rfl, rfl⟩
    rcases pv e.2.val hp with ⟨j, hj⟩ | ⟨n, hvx, -, hvn⟩
    · exfalso
      rw [prefix_getElem? pre1 hj] at hkB
      cases hkB
    have hold : ¬ RegHolds st e.1.val e.2.val := fun h =>
      BeamcProofs.CertCheck.RetWord.not_pend_of_reg pf fa h hvx hp
    have hlu : e.2.val < ar.nodes.val.length := by
      obtain ⟨m, hm1, -⟩ := hvx
      exact (List.getElem?_eq_some_iff.mp hm1).1
    obtain ⟨q, hq, hqe⟩ := BeamcProofs.CertCheck.BarRetReg.result_ret R run onlyR fa2.2.2.1 ba1
      fa1.2.2.2.1 hold (lt_of_lt_of_le hlu pre1.length_le) hrx
    have hqe : q.val = e.1.val := by first | exact hqe | exact hqe.symm
    have hmb : e.2 ∈ bar.results.val := by rw [hbr]; exact hm
    have hty : X.f.val_types.val[n]? = some .Term := by
      obtain ⟨m, hm1, hm2⟩ := hvx
      rw [← hm2]
      exact resTy bar hbar e.2 hmb m hm1
    have bat := BeamcProofs.CertCheck.RetWord.barAt_of (p := .reg e.1.val) hpc hsg ht hi hte fa2 uq2 ba pf pf2 hp
      hvx hrx
    rcases retW q hq with ⟨x, hx⟩ | ⟨hnv, -⟩
    · rw [hqe] at hx
      have rep : LaneRepr (H (i + 1)) .Term ((RR ar0 w0 (i + 1)).reg e.1.val) x := by
        rw [hH, hRR]
        exact hx
      rw [BeamcProofs.CertCheck.RetWord.pwOf_val bat hrx hty rep] at hvn
      have hl := (BeamcProofs.CertCheck.BootShape.laneValue_of_laneRepr rep).1
      exact ⟨_, x, excVn_some hvn, by rw [hl]; exact hx⟩
    · -- the call raised: no value, and the leaf means the raw word
      have hno : (pwOf X RR H ci pi ar0 w0).val n = none := by
        unfold Rets.val
        rw [BeamcProofs.CertCheck.RetWord.pwOf_eq bat hrx]
        show BeamcProofs.CertCheck.RetWord.retVal X.f (H (i + 1)) ((RR ar0 w0 (i + 1)).reg e.1.val) n = none
        unfold BeamcProofs.CertCheck.RetWord.retVal
        rw [dif_neg]
        rintro ⟨v, t, ht1, hr1⟩
        obtain rfl : t = .Term := Option.some.inj (ht1.symm.trans hty)
        rw [hRR, ← hqe, hnv] at hr1
        exact BeamcProofs.Sim.FullRepr.not_theNonValue hr1
      rw [hno] at hvn
      rcases pp e.2.val hp with ⟨j', hj'⟩ | ⟨n', w, hv', hw, hnp⟩
      · exfalso
        rw [prefix_getElem? (preY.trans pre1) hj'] at hkB
        cases hkB
      have hw' := BeamcProofs.CertCheck.RetWord.pwRet_of (R := RR) (H := H) hpc hsg ht hi hte fa2 uq2 ba pf pf2
        e.1.val e.2.val n' w hrx hp (hv'.mono preY) hw
      have ew : w = BeamcProofs.Sim.MachEv.theNonValue := by rw [← hw', hRR, ← hqe, hnv]
      rw [ew] at hnp
      refine ⟨.I64, .i64 (Int64.ofInt BeamcProofs.Sim.MachEv.theNonValue.toInt), ?_, ?_⟩
      · unfold excVn
        rw [if_pos ⟨hp, ⟨bar, hbar, e.2, hmb, rfl⟩, hvn, .inl ⟨hnp, hnot11⟩⟩, hnp]
        rfl
      · rw [← hqe, hnv]
        rfl
  · obtain ⟨lo, hi1⟩ := hnew fa1.2.2.1
    obtain ⟨n, hn⟩ := l1.2.2.1 fa1.2.2.1 _ _ lo (List.getElem?_eq_getElem hi1)
    rw [List.getElem?_eq_getElem hi1] at hkB
    rw [hn] at hkB
    cases hkB

/-- The paired old `.Fresh` flag node of a branch-only `MapGetElements { fail: Some(_) }`:
`vals.val[0]` is `flag`, every later entry is non-`Fresh`, and `flag` is unreferenced, unpinned,
and absent from literals, state, and heap/term word bases. -/
def MapGetFlag (ar : Arena) (st : certcheck_mach.MState) (psT : certcheck_mach.path_check.P) (step : U32)
    (lits : certcheck_word.Lits) (pin : Nat → Option (BitVec 64)) (flag : U32) : Prop :=
  (∃ k, (wArena ar)[flag.val]? = some (.Fresh k)) ∧
  (∀ e ∈ psT.bar_res.val, e.1 = step →
    e.2.val[0]? = some flag ∧
    ∀ j, 0 < j → ∀ t, e.2.val[j]? = some t → ∀ k, ar.nodes.val[t.val]? ≠ some (.Fresh k)) ∧
  ¬ BeamcProofs.CertCheck.Live.StateNode st flag.val ∧
  (∀ (i : Nat) (nd : WNode), (wArena ar)[i]? = some nd →
    ∀ ch ∈ BeamcProofs.CertCheck.EvalStable.kidsW nd, ch.val ≠ flag.val) ∧
  (∀ p ∈ lits.v.val, p.1.val ≠ flag.val) ∧
  (∀ b o sz, 0 < sz.val → BeamcProofs.CertCheck.Region.HeapWord b o sz st → b.val ≠ flag.val) ∧
  (∀ b o sz, 0 < sz.val → BeamcProofs.CertCheck.Region.TermWord b o sz st → b.val ≠ flag.val)

/-- `paired_with_flag` answering `true` when the last entry for `step` starts with a `Fresh` node. -/
private theorem pairedWithFlag_of_last
    {ar : Arena} {l : Slice (U32 × alloc.vec.Vec U32)} {step : U32} {v : alloc.vec.Vec U32}
    {flag kf : U32} {b : Bool}
    (h : certcheck_mach.path_check.paired_with_flag ar l step = ok b)
    (hlast : BeamcProofs.CertCheck.CutWalk.lastAt step l.val = some v)
    (hf0 : v.val[0]? = some flag)
    (hfn : ar.nodes.val[flag.val]? = some (.Fresh kf)) :
    b = true := by
  unfold certcheck_mach.path_check.paired_with_flag certcheck_mach.path_check.paired_with_flag_loop at h
  have H : ∀ (b' : Bool), b' = b →
      (∀ w, BeamcProofs.CertCheck.CutWalk.lastAt step l.val = some w →
        w.val[0]? = some flag → ar.nodes.val[flag.val]? = some (.Fresh kf) → b' = true) := by
    intro b' hb'
    subst hb'
    refine BeamcProofs.Opt.Escape.loop_success
      (fun (y : Bool × Usize) => certcheck_mach.path_check.paired_with_flag_loop.body ar l step y.1 y.2)
      (fun y => ∀ w, BeamcProofs.CertCheck.CutWalk.lastAt step (l.val.take y.2.val) = some w →
        w.val[0]? = some flag → ar.nodes.val[flag.val]? = some (.Fresh kf) → y.1 = true)
      (fun b0 => ∀ w, BeamcProofs.CertCheck.CutWalk.lastAt step l.val = some w →
        w.val[0]? = some flag → ar.nodes.val[flag.val]? = some (.Fresh kf) → b0 = true)
      ?_ ?_ _ _ (fun w hw => by simp [BeamcProofs.CertCheck.CutWalk.lastAt] at hw) h
    · rintro ⟨o, jj⟩ y inv step0
      unfold certcheck_mach.path_check.paired_with_flag_loop.body at step0
      dsimp only at step0 inv
      split at step0
      · peel_bind step0 as ⟨i1, w1⟩ with hw1
        obtain ⟨hl, he⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ hw1
        change (Std.bind _ _) = _ at step0
        peel_bind step0 as o1 with ho1
        peel_bind step0 as j1 with hj1
        have ej : j1.val = jj.val + 1 := by
          have := UScalar.add_equiv jj 1#usize
          rw [hj1] at this
          simpa using this.2.1
        ok_inj step0; subst step0
        dsimp only
        intro w hw hw0 hfn'
        rw [ej, List.take_add_one, List.getElem?_eq_getElem hl] at hw
        simp only [Option.toList_some] at hw
        rw [BeamcProofs.CertCheck.CutWalk.lastAt_snoc, ← he] at hw
        split at ho1
        · rename_i heq
          rw [ite_eq_left heq] at hw
          have ew := Option.some.inj hw
          subst ew
          unfold certcheck_mach.path_check.starts_with_fresh at ho1
          peel_bind ho1 as emp with hemp
          have hlen : 0 < w1.val.length := (List.getElem?_eq_some_iff.mp hw0).1
          have hemp_f : emp = false := by
            unfold core.slice.Slice.is_empty at hemp
            have hne : w1.val.length ≠ 0 := Nat.ne_of_gt hlen
            have := Result.ok_injective hemp
            rw [← this]
            exact decide_eq_false (by
              intro h0
              exact hne (by simpa [Slice.length] using h0))
          subst hemp_f
          simp only [Bool.false_eq_true, ↓reduceIte] at ho1
          peel_bind ho1 as i0 with hi0
          have h0s := BeamcProofs.Ssa.sidx_ok _ _ _ hi0
          rcases h0s with ⟨h0lt, hei0⟩
          have h0lt' : 0 < w1.val.length := by simpa [alloc.vec.Vec.deref] using h0lt
          have eflag : i0 = flag := by
            have hw0' := hw0
            rw [List.getElem?_eq_getElem h0lt'] at hw0'
            have hei0' : w1.val[0]'h0lt' = i0 := by
              simpa [alloc.vec.Vec.deref] using hei0.symm
            rw [hei0'] at hw0'
            exact Option.some.inj hw0'
          subst i0
          peel_bind ho1 as nd with hnd
          unfold ssa_sym.sym.Arena.get at hnd
          peel_bind hnd as idx with hidx
          have hnds := BeamcProofs.Ssa.vidx_ok _ _ _ hnd
          rcases hnds with ⟨hlt_nd, hend'⟩
          have en : nd = .Fresh kf := by
            have hcast : idx.val = flag.val := by
              have := congrArg UScalar.val (Result.ok_injective hidx)
              have hf0v : w1.val[0]'h0lt' = flag := by
                rw [List.getElem?_eq_getElem h0lt'] at hw0
                exact Option.some.inj hw0
              have hmod : flag.val < 2 ^ System.Platform.numBits := by
                have := flag.hBounds
                cases hnb : System.Platform.numBits with
                | zero => exact absurd hnb (by cases System.Platform.numBits_eq <;> omega)
                | succ k =>
                  have hge : 32 ≤ System.Platform.numBits := by
                    cases System.Platform.numBits_eq <;> omega
                  have hlt32 : flag.val < 2 ^ 32 := by simpa [U32.numBits] using this
                  exact Nat.lt_of_lt_of_le hlt32 (Nat.pow_le_pow_right (by decide) (by omega))
              rw [← this]
              simpa [UScalar.cast_val_eq, hf0v, Nat.mod_eq_of_lt hmod]
            have hnd_opt : ar.nodes.val[idx.val]? = some nd := by
              rw [List.getElem?_eq_getElem hlt_nd, ← hend']
            rw [hcast] at hnd_opt
            exact Option.some.inj (Eq.trans hnd_opt.symm hfn')
          rw [en] at ho1
          exact (Result.ok_injective ho1).symm
        · rename_i hne
          rw [ite_eq_right hne] at hw
          rw [← Result.ok_injective ho1]
          exact inv w hw hw0 hfn'
      · simp at step0
    · rintro ⟨o, jj⟩ y inv step0
      unfold certcheck_mach.path_check.paired_with_flag_loop.body at step0
      dsimp only at step0 inv
      split at step0
      · peel_bind step0 as ⟨i1, w1⟩
        change (Std.bind _ _) = _ at step0
        peel_bind step0
        peel_bind step0
        simp at step0
      · rename_i hge
        have hge' : ¬ jj.val < l.val.length := hge
        rw [List.take_of_length_le (by omega)] at inv
        rw [← ControlFlow.done.inj (Result.ok_injective step0)]
        exact inv
  exact H b rfl v hlast hf0 hfn

/-- No term fact of a paired `MapGetElements` barrier is a `Fresh` node in `ar1`:
if the barrier is unpaired, `resSub` forces `res = []`; if paired with leading `flag`,
`paired_with_flag` skips `res[0]` and every `res[j]` (`j ≥ 1`) is non-`Fresh` in `ar`. -/
private theorem terms_noFresh_mapGet
    {ar ar1 ar2 : Arena} {seg : opt_verify.seg.Segment} {st st2 : certcheck_mach.MState}
    {psT : certcheck_mach.path_check.P} {cur cur2 : certcheck_mach.Cursor}
    {step : U32} {vals res terms : alloc.vec.Vec U32} {flag : U32}
    (bp : BarParts ar seg st psT cur step vals ar1 res terms ar2 st2 cur2)
    (hfl : ∃ kf, (wArena ar)[flag.val]? = some (.Fresh kf))
    (hvals : ∀ e ∈ psT.bar_res.val, e.1 = step →
      e.2.val[0]? = some flag ∧
      ∀ j, 0 < j → ∀ t, e.2.val[j]? = some t → ∀ k, ar.nodes.val[t.val]? ≠ some (.Fresh k))
    (resSub : ∀ y ∈ res.val, (∃ k, ar.nodes.val[y.val]? = some (.Val k)) ∨ y = flag)
    (valsVal : ∀ t ∈ vals.val, (∃ k, ar.nodes.val[t.val]? = some (.Val k)) ∨
      ∃ k, ar.nodes.val[t.val]? = some (.Fresh k))
    (fa1 : Facts ar1) :
    ∀ t ∈ (alloc.vec.Vec.deref terms).val, ¬ ∃ k, ar1.nodes.val[t.val]? = some (.Fresh k) := by
  obtain ⟨kf, hfw⟩ := hfl
  have hfn : ar.nodes.val[flag.val]? = some (.Fresh kf) := by
    rw [BeamcProofs.CertCheck.PathValBridge.wArena_getElem?] at hfw
    cases hn : ar.nodes.val[flag.val]? with
    | none => simp [hn] at hfw
    | some n =>
      rw [hn] at hfw
      simp only [Option.map_some, Option.some.injEq] at hfw
      cases n <;> simp [ofExtractedLeaf, decodeLeaf, ofExtracted] at hfw
      · exact congrArg (fun x => some (BeamcCore.Opt.ssa_sym.sym.Node.Fresh x)) hfw
      · split at hfw <;> [cases hfw; split at hfw <;> [cases hfw; split at hfw <;> cases hfw]]
  have hbp1 := bp.1
  have hbp221 := bp.2.2.1
  obtain ⟨-, l1, -, -, i, ss, nres, t0, -, -, -, h0, hv0, hl1, hts⟩ := bp
  obtain ⟨hb, hlast⟩ := BeamcProofs.CertCheck.CutWalk.loop0_last h0
  by_cases hex : ∃ e ∈ psT.bar_res.val, e.1 = step
  · obtain ⟨v, hv⟩ := BeamcProofs.CertCheck.CutWalk.lastAt_some hex
    have ev : vals = v := hv0.symm.trans (hlast v hv)
    have hvm : ∃ e ∈ psT.bar_res.val, e.1 = step ∧ e.2 = v := by
      have haux : ∀ (l : List (U32 × alloc.vec.Vec U32)),
          BeamcProofs.CertCheck.CutWalk.lastAt step l = some v → ∃ e ∈ l, e.1 = step ∧ e.2 = v := by
        intro l hl
        induction l using List.reverseRecOn with
        | nil => simp [BeamcProofs.CertCheck.CutWalk.lastAt] at hl
        | append_singleton l x ih =>
          rw [BeamcProofs.CertCheck.CutWalk.lastAt_snoc] at hl
          by_cases hx : x.1 = step
          · rw [ite_eq_left hx] at hl
            exact ⟨x, List.mem_append_right _ (List.mem_singleton_self _), hx, Option.some.inj hl⟩
          · rw [ite_eq_right hx] at hl
            obtain ⟨e, he, hs, hv'⟩ := ih hl
            exact ⟨e, List.mem_append_left _ he, hs, hv'⟩
      exact haux psT.bar_res.val hv
    obtain ⟨_, hmem, hst, he2⟩ := hvm
    have ⟨hf0, hrest⟩ := hvals _ hmem hst
    rw [he2] at hf0 hrest
    unfold certcheck_mach.path_check.barrier_terms at hts
    obtain ⟨b, hpv, hts⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hts
    cases b with
    | true =>
      intro t ht
      rw [if_pos rfl] at hts
      rw [BeamcProofs.Ssa.deref_val, ← Result.ok_injective hts] at ht
      simp at ht
    | false =>
      rw [if_neg Bool.false_ne_true] at hts
      rw [hb] at hpv
      have hlen := BeamcProofs.CertCheck.CutWalk.withValue_len hpv v
        (by rw [BeamcProofs.Ssa.deref_val]; exact hv)
      have hlen' : v.val.length = res.val.length := by
        rw [hlen, ← BeamcProofs.Ssa.deref_val res]; rfl
      obtain ⟨n1, n2⟩ := BeamcProofs.CertCheck.CutWalk.loop1_len hl1
      have hres_eq : res.val = v.val := by
        rw [n2 (by rw [ev]; omega), ev]
      obtain ⟨b1, hpf, hts⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hts
      have hb1 : b1 = true := pairedWithFlag_of_last hpf (by rw [hb, BeamcProofs.Ssa.deref_val]; exact hv) hf0
        (prefix_getElem? l1.1 hfn)
      rw [hb1, if_pos rfl] at hts
      have hv_pos : 0 < v.val.length := (List.getElem?_eq_some_iff.mp hf0).1
      obtain ⟨b2, hb2, hts⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hts
      have hb2_f : b2 = false := by
        unfold core.slice.Slice.is_empty at hb2
        have hb2' := Result.ok_injective hb2
        rw [← hb2']
        simp only [decide_eq_false_iff_not]
        have : (alloc.vec.Vec.deref res).length = v.val.length := by
          simp [alloc.vec.Vec.deref, hres_eq]
        omega
      rw [hb2_f, ite_eq_right Bool.false_ne_true] at hts
      obtain ⟨s, hs, hts⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hts
      have hlen1 : (1#usize : Usize).val ≤ (alloc.vec.Vec.deref res).length := by
        have : (alloc.vec.Vec.deref res).length = v.val.length := by
          simp [alloc.vec.Vec.deref, hres_eq]
        change 1 ≤ _
        omega
      have sp := core.slice.index.SliceIndexRangeFromUsizeSlice.index.step_spec { start := 1#usize }
        (alloc.vec.Vec.deref res) hlen1
      unfold core.slice.index.Slice.index at hs
      rw [show (core.slice.index.SliceIndexRangeFromUsizeSlice U32).index { start := 1#usize }
        (alloc.vec.Vec.deref res) =
        core.slice.index.SliceIndexRangeFromUsizeSlice.index { start := 1#usize }
        (alloc.vec.Vec.deref res) from rfl] at hs
      rw [hs] at sp
      simp only [Aeneas.Std.WP.spec_ok] at sp
      intro t ht ⟨k, hft⟩
      have htm : t ∈ s.val := BeamcProofs.CertCheck.TgtBarrier.termSubset_sub hts t
        (by rwa [BeamcProofs.Ssa.deref_val] at ht)
      rw [sp.1, BeamcProofs.Ssa.deref_val, hres_eq] at htm
      obtain ⟨j, hvt⟩ := List.mem_iff_getElem?.mp htm
      rw [List.getElem?_drop] at hvt
      have hmv : t ∈ vals.val := by rw [ev]; exact List.mem_of_getElem? hvt
      rcases valsVal t hmv with ⟨u, hu⟩ | ⟨u, hu⟩
      · have e := (prefix_getElem? l1.1 hu).symm.trans hft; simp at e
      · exact hrest (1 + j) (by omega) t hvt u hu
  · have hv_nil : vals.val = [] := by
      rcases hbp1 with h0' | ⟨e, he, hst, -⟩
      · exact h0'
      · exact absurd ⟨e, he, hst⟩ hex
    intro t ht _
    have hm : t ∈ res.val := by
      have := hbp221 t ht
      rwa [BeamcProofs.Ssa.deref_val] at this
    rcases l1.2.2.2 t hm with h | h
    · rw [hv_nil] at h; cases h
    · have hge := (h fa1.2.2.1).1
      rcases resSub t hm with ⟨u, hu⟩ | rfl
      · have hlt := (List.getElem?_eq_some_iff.mp hu).1; omega
      · have hlt := (List.getElem?_eq_some_iff.mp hfn).1; omega
/-- `record_ctx_slots` is a no-op when `is_bs_start_match_barrier` is `false`. -/
private theorem record_ctx_slots_eq_of_false {st st' : certcheck_mach.MState} {op : U32} {imm : Slice U64}
    {terms : Slice U32} (hn : certcheck_mach.path_check.is_bs_start_match_barrier op imm = ok false)
    (h : certcheck_mach.path_check.record_ctx_slots st op imm terms = ok st') :
    st' = st := by
  unfold certcheck_mach.path_check.record_ctx_slots at h
  rw [hn] at h
  simpa using h.symm

/-- `next_event_loop.body` copies `imm` unchanged into `Ev.Barrier`. -/
private theorem barrierEv_imm {s : opt_verify.seg.Segment} {choices : Slice U32}
    {y : WState} {ar' : Arena} {st' : certcheck_mach.MState} {cur' : certcheck_mach.Cursor}
    {step op : U32} {imm : alloc.vec.Vec U64} {a : alloc.vec.Vec U32}
    (h : Iter s choices y (ar', st', cur', .Barrier step op imm a, false))
    {stp : opt_verify.seg.SymStep} (hs : s.steps.val[step.val]? = some stp) {op' imm' args' roots'}
    (hk : stp.kind = .Barrier op' imm' args' roots') : imm' = imm := by
  obtain ⟨ar, st, cur, ev, run⟩ := y
  have hrun : run = true := BeamcProofs.RouteB.Checker.Walk.iter_running h
  subst hrun
  have stepE : step = cur.step := (BeamcProofs.CertCheck.CutEndLabel.body_barrier' h rfl).1.1
  change certcheck_mach.next_event_loop.body s choices ar st cur ev true =
    ok (cont (ar', st', cur', certcheck_mach.Ev.Barrier step op imm a, false)) at h
  unfold certcheck_mach.next_event_loop.body at h
  simp only [↓reduceIte] at h
  split at h
  · have he := Result.ok_injective h; simp at he
  obtain ⟨i2a, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  split at h
  · have he := Result.ok_injective h; simp at he
  obtain ⟨i, hi, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨ss, hss, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  have hst : ss = stp := by
    have hidx := BeamcProofs.CertCheck.CutWalk.step_at hi hss
    rw [← stepE] at hidx
    exact Option.some.inj (hidx.symm.trans hs)
  subst hst
  simp only [hk] at h
  obtain ⟨bb, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  by_cases hbb : bb = true
  · subst hbb
    simp only [↓reduceIte] at h
    obtain ⟨⟨a', ar1, st1⟩, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    obtain ⟨b1, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    split at h
    · have he := Result.ok_injective h; simp at he
    obtain ⟨b2, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    split at h
    · obtain ⟨⟨b3, ar2, st2⟩, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      change (if b3 = true then _ else _) = _ at h
      split at h
      · obtain ⟨carry, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
        obtain ⟨st3, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
        obtain ⟨st4, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
        have he := Result.ok_injective h; simp at he
      · have he := Result.ok_injective h; simp at he
    · have he := Result.ok_injective h; simp at he
  · simp only [hbb] at h
    obtain ⟨⟨a', ar1, st1⟩, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    obtain ⟨b1, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    split at h
    · have he := Result.ok_injective h; simp at he
    obtain ⟨b2, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    split at h
    · have he := Result.ok_injective h; simp at he
    obtain ⟨v, hv, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    have he := Result.ok_injective h
    have hv_eq : v = imm := by
      simp only [ControlFlow.cont.injEq, Prod.mk.injEq, certcheck_mach.Ev.Barrier.injEq] at he
      exact he.2.2.2.1.2.2.1
    subst hv_eq
    unfold alloc.vec.CloneVec.clone Slice.clone at hv
    simp only [bind_tc_eq] at hv
    have hlc : ∀ {c : U64 → Result U64}, (∀ a, c a = ok a) → ∀ l : List U64, List.clone c l = ok ⟨l, rfl⟩ := by
      intro c hc l; induction l with
      | nil => rfl
      | cons a tl ih =>
        unfold List.clone at ih ⊢
        simp only [List.mapM_with_length, bind_tc_eq]
        rw [ih, bind_ok, hc a, bind_ok]; rfl
    rw [hlc (fun _ => rfl), bind_ok, bind_ok] at hv
    have e := Result.ok_injective hv
    cases imm'; simpa [Slice.val_from] using e

/-- `tgt_event` on a barrier with `is_bs_start_match_barrier = false` preserves `st1` unchanged. -/
private theorem tgtEvent_barrier_ctx_eq {ar ar2 : Arena} {seg : opt_verify.seg.Segment}
    {st st2 : certcheck_mach.MState} {ps ps1 : certcheck_mach.path_check.P}
    {cur cur2 : certcheck_mach.Cursor} {step op : U32} {imm : alloc.vec.Vec U64} {args : alloc.vec.Vec U32}
    (hn : certcheck_mach.path_check.is_bs_start_match_barrier op (alloc.vec.Vec.deref imm) = ok false)
    (h : certcheck_mach.path_check.tgt_event ar seg st ps cur (.Barrier step op imm args) =
      ok ((opt_verify.VALID, none), ar2, st2, ps1, cur2)) :
    ∃ (vals : alloc.vec.Vec U32) (ar1 arB : Arena) (res terms : alloc.vec.Vec U32)
      (st1 stB : certcheck_mach.MState) (psMid psAsp : certcheck_mach.path_check.P),
      BarParts ar seg st ps cur step vals ar1 res terms arB stB cur2 ∧
      certcheck_mach.finish_barrier ar1 seg st step (alloc.vec.Vec.deref res)
        (alloc.vec.Vec.deref terms) cur = ok (true, arB, st1, cur2) ∧
      stB = st1 ∧
      certcheck_mach.path_check.apply_src_projs arB stB psMid step = ok (ar2, st2, psAsp) := by
  unfold certcheck_mach.path_check.tgt_event at h
  simp only at h
  obtain ⟨i, hi, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨ss, hss, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨nres, hnres, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨t0, h0, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  change (Std.bind _ _) = _ at h
  obtain ⟨⟨ar1', res'⟩, h1, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  change (Std.bind _ _) = _ at h
  obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  change (Std.bind _ _) = _ at h
  obtain ⟨terms', ht, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  change (Std.bind _ _) = _ at h
  obtain ⟨⟨b, ar3, st1', cur1⟩, hf', h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  by_cases hb : b = true
  · subst hb
    obtain ⟨st1'', hrec, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    have heq_rec := record_ctx_slots_eq_of_false hn hrec
    rw [heq_rec] at h
    obtain ⟨⟨ar4', st4', ps4'⟩, hasp', h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    split at h
    · obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      have he := Result.ok_injective h
      simp only [Prod.mk.injEq] at he
      obtain ⟨-, h_ar, h_st, -, h_cur⟩ := he
      subst h_ar; subst h_st; subst h_cur
      exact ⟨t0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2, ar1', ar3, res', terms', st1', st1', _, ps4',
        ⟨by simpa using BeamcProofs.CertCheck.TgtBarrier.loop0_vals h0 (.inl rfl),
         BeamcProofs.CertCheck.TgtBarrier.loop1_spec h1 rfl,
         fun t htm => BeamcProofs.CertCheck.TgtBarrier.barrierTerms_sub ht t
           (by simpa [BeamcProofs.Ssa.deref_val] using htm),
         ⟨st1', hf', st1'.ctx_slots, rfl⟩,
         i, ss, nres, t0, hi, hss, hnres, h0, rfl, h1, ht⟩, hf', rfl, hasp'⟩
    · obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      have he := Result.ok_injective h
      simp only [Prod.mk.injEq] at he
      obtain ⟨-, h_ar, h_st, -, h_cur⟩ := he
      subst h_ar; subst h_st; subst h_cur
      exact ⟨t0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2, ar1', ar3, res', terms', st1', st1', _, ps4',
        ⟨by simpa using BeamcProofs.CertCheck.TgtBarrier.loop0_vals h0 (.inl rfl),
         BeamcProofs.CertCheck.TgtBarrier.loop1_spec h1 rfl,
         fun t htm => BeamcProofs.CertCheck.TgtBarrier.barrierTerms_sub ht t
           (by simpa [BeamcProofs.Ssa.deref_val] using htm),
         ⟨st1', hf', st1'.ctx_slots, rfl⟩,
         i, ss, nres, t0, hi, hss, hnres, h0, rfl, h1, ht⟩, hf', rfl, hasp'⟩
  · simp only [hb] at h
    have he := Result.ok_injective h
    simp only [Prod.mk.injEq, certcheck.CC_SYNC, opt_verify.VALID] at he
    cases he.1.1

/-- Every `Load` node named directly by `st.terms`, `st.tags`, or `st.sizes` has epoch `≤ st.epoch`. -/
private def TfsEpochLe (ar : Arena) (st : certcheck_mach.MState) : Prop :=
  (∀ t ∈ st.terms.val, ∀ a ep, ar.nodes.val[t.val]? = some (.Load a ep) → ep.val ≤ st.epoch.val) ∧
  (∀ e ∈ st.tags.val, ∀ a ep, ar.nodes.val[e.1.val]? = some (.Load a ep) → ep.val ≤ st.epoch.val) ∧
  (∀ e ∈ st.sizes.val, ∀ a ep, ar.nodes.val[e.1.val]? = some (.Load a ep) → ep.val ≤ st.epoch.val)

private theorem tfsEpochLe_of_step {ar ar' : Arena} {st st' : certcheck_mach.MState}
    (h : BeamcProofs.CertCheck.Coh.Step (ar, st) (ar', st')) (ht : TfsEpochLe ar st)
    (htms : st'.terms = st.terms) (hbl : BeamcProofs.CertCheck.Region.RegionBelow st ar.nodes.val.length) :
    TfsEpochLe ar' st' := by
  have he : st'.epoch = st.epoch := h.2.2.2.2.1
  have htg : st'.tags = st.tags := (BeamcProofs.CertCheck.TagsWalk.step_facts h).1.1
  have hsz : st'.sizes = st.sizes := (BeamcProofs.CertCheck.TagsWalk.step_facts h).1.2
  have pre : ar.nodes.val <+: ar'.nodes.val := h.1.1
  have old : ∀ {i a ep}, i < ar.nodes.val.length → ar'.nodes.val[i]? = some (.Load a ep) →
      ar.nodes.val[i]? = some (.Load a ep) := fun hi hld => by
    cases h0 : ar.nodes.val[i]? with
    | none => rw [List.getElem?_eq_none_iff] at h0; omega
    | some nd =>
      have := prefix_getElem? pre h0; rw [hld] at this; cases this; rfl
  refine ⟨fun t hmem a ep hld => ?_, fun e hmem a ep hld => ?_, fun e hmem a ep hld => ?_⟩
  · rw [htms] at hmem; rw [he]
    exact ht.1 t hmem a ep (old (hbl.2.1 t (by simpa [BeamcProofs.Ssa.deref_val] using hmem)) hld)
  · rw [htg] at hmem; rw [he]
    exact ht.2.1 e hmem a ep (old (hbl.1 e (by simpa [BeamcProofs.Ssa.deref_val] using hmem)) hld)
  · rw [hsz] at hmem; rw [he]
    exact ht.2.2 e hmem a ep (old (hbl.2.2.1 e (by simpa [BeamcProofs.Ssa.deref_val] using hmem)) hld)

private theorem tfsEpochLe_of_applySrcProjs {ar ar1 : Arena} {st st1 : certcheck_mach.MState}
    {ps ps1 : certcheck_mach.path_check.P} {at_ : U32}
    (h : certcheck_mach.path_check.apply_src_projs ar st ps at_ = ok (ar1, st1, ps1))
    (hov : ar1.overflow = false) (ht : TfsEpochLe ar st)
    (hbl : BeamcProofs.CertCheck.Region.RegionBelow st ar.nodes.val.length)
    (hpw0 : ps.src_proj_words.val = []) :
    TfsEpochLe ar1 st1 := by
  obtain ⟨pre, -, ⟨_, _, _, _⟩, -⟩ := BeamcProofs.CertCheck.CutWalk.apply_src_projs_fields h
  have hep : st1.epoch = st.epoch := by
    unfold certcheck_mach.path_check.apply_src_projs at h
    obtain ⟨⟨a', s', w'⟩, hl, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    have e := Result.ok_injective h; simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, rfl, -⟩ := e
    unfold certcheck_mach.path_check.apply_src_projs_loop at hl
    refine BeamcProofs.Opt.Escape.loop_success _
      (fun y => y.2.1.epoch = st.epoch) (fun y => y.2.1.epoch = st.epoch) ?_ ?_ _ _ rfl hl
    · rintro ⟨a, s, ws, kl, j⟩ x' he step
      unfold certcheck_mach.path_check.apply_src_projs_loop.body at step; dsimp only at step
      split at step
      · obtain ⟨_, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        obtain ⟨⟨_, s4, _, _⟩, hbr, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        obtain ⟨_, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        cases Result.ok_injective step
        split at hbr
        · obtain ⟨_, -, hbr⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hbr
          obtain ⟨⟨_, _⟩, -, hbr⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hbr
          split at hbr
          · obtain ⟨_, -, hbr⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hbr
            obtain ⟨_, -, hbr⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hbr
            obtain ⟨_, -, hbr⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hbr
            obtain ⟨_, -, hbr⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hbr
            obtain ⟨_, -, hbr⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hbr
            obtain ⟨_, -, hbr⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hbr
            obtain ⟨⟨_, _⟩, -, hbr⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hbr
            obtain ⟨⟨_, _⟩, -, hbr⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hbr
            obtain ⟨⟨_, _⟩, -, hbr⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hbr
            obtain ⟨_, -, hbr⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hbr
            cases Result.ok_injective hbr; exact he
          · obtain ⟨_, -, hbr⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hbr
            cases Result.ok_injective hbr; exact he
        · cases Result.ok_injective hbr; exact he
      · cases Result.ok_injective step
    · rintro ⟨a, s, ws, kl, j⟩ x' he step
      unfold certcheck_mach.path_check.apply_src_projs_loop.body at step; dsimp only at step
      split at step
      · obtain ⟨_, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        obtain ⟨⟨_, _, _, _⟩, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        obtain ⟨_, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        cases Result.ok_injective step
      · cases Result.ok_injective step; exact he
  have hspec := BeamcProofs.CertCheck.ApplySrcProjs.apply_src_projs_tts h hov
    (fun t hm => hbl.2.1 t (by simpa [BeamcProofs.Ssa.deref_val] using hm))
    (fun q hq => by rw [hpw0] at hq; cases hq)
  have old : ∀ {i a ep}, i < ar.nodes.val.length → ar1.nodes.val[i]? = some (.Load a ep) →
      ar.nodes.val[i]? = some (.Load a ep) := fun hi hld => by
    cases h0 : ar.nodes.val[i]? with
    | none => rw [List.getElem?_eq_none_iff] at h0; omega
    | some nd =>
      have := prefix_getElem? pre h0; rw [hld] at this; cases this; rfl
  have hq_ep : ∀ {q : U32 × U32} {a ep}, q ∈ ps1.src_proj_words.val →
      ar1.nodes.val[q.2.val]? = some (.Load a ep) → ep.val ≤ st.epoch.val := by
    intro q a ep hq hld
    rcases hspec.2.2.2.2.2 q hq with h0 | ⟨_, _, _, _, a', hld'⟩
    · rw [hpw0] at h0; cases h0
    · rw [hld'] at hld; cases hld; exact le_rfl
  refine ⟨fun t hm a ep hld => ?_, fun e hm a ep hld => ?_, fun e hm a ep hld => ?_⟩
  · rw [hep]
    rcases hspec.2.1 t hm with h0 | ⟨q, hq, hqt⟩
    · exact ht.1 t h0 a ep (old (hbl.2.1 t (by simpa [BeamcProofs.Ssa.deref_val] using h0)) hld)
    · rw [← hqt] at hld; exact hq_ep hq hld
  · rw [hep]
    rcases hspec.2.2.2.1 e hm with h0 | ⟨_, _, _, _, (⟨h1, _, hval, _⟩ | ⟨q, hq, _, _⟩ | ⟨q, hq, _, hqe⟩)⟩
    · exact ht.2.1 e h0 a ep (old (hbl.1 e (by simpa [BeamcProofs.Ssa.deref_val] using h0)) hld)
    · have := prefix_getElem? pre hval; rw [hld] at this; cases this
    · rw [hpw0] at hq; cases hq
    · rw [← hqe] at hld; exact hq_ep hq hld
  · rw [hep]
    rcases hspec.2.2.2.2.1 e hm with h0 | ⟨_, _, _, _, _, (⟨h1, _, hval, _⟩ | ⟨q, hq, _, _⟩ | ⟨q, hq, _, hqe⟩)⟩
    · exact ht.2.2 e h0 a ep (old (hbl.2.2.1 e (by simpa [BeamcProofs.Ssa.deref_val] using h0)) hld)
    · have := prefix_getElem? pre hval; rw [hld] at this; cases this
    · rw [hpw0] at hq; cases hq
    · rw [← hqe] at hld; exact hq_ep hq hld

private theorem tfsEpochLe_of_start {f : BeamcCore.Opt.ssa.SsaFunction}
    {cert : BeamcCore.Opt.certfmt.Cert} {abi : certcheck_mach.path_check.Abi}
    {bifs : Slice (U32 × U32 × Usize)} {c : Nat} {ar0 ar3 ar4 : Arena} {w0 w1 : U64}
    {st stM : certcheck_mach.MState} {env : alloc.vec.Vec U32} {rd : alloc.vec.Vec Bool}
    {lits : certcheck_word.Lits} {ci : Usize}
    (hsr : BeamcProofs.CertCheck.CutWalk.StartRun f cert abi bifs c ar0 w0 w1 ar3 st env rd lits)
    (hsm : BeamcProofs.CertCheck.SrcMustFacts.srcMustStep ar4 f cert ci st = ok stM)
    (pre : ar3.nodes.val <+: ar4.nodes.val) (hov3 : ar3.overflow = false) :
    TfsEpochLe ar4 stM := by
  have hst := BeamcProofs.CertCheck.TagsWalk.startRun_facts hsr
  have hsb := BeamcProofs.CertCheck.SrcMustFacts.srcMustStep_below hsm
  have noLd : ∀ t ∈ st.terms.val, ∀ a ep, ar4.nodes.val[t.val]? ≠ some (.Load a ep) := by
    intro t hm a ep hld
    obtain ⟨ov, hu3, -⟩ := BeamcProofs.CertCheck.StartTerms.terms_startRun hsr hov3 t hm
    have := prefix_getElem? pre hu3; rw [hld] at this; cases this
  refine ⟨fun t hm a ep hld => ?_, fun e hm a ep hld => ?_, fun e hm a ep hld => ?_⟩
  · exact absurd hld (noLd t (by rwa [hsb.1] at hm) a ep)
  · rcases hsb.2.1 e hm with h0 | ⟨hm', _⟩
    · rw [hst.1.1] at h0; cases h0
    · exact absurd hld (noLd e.1 hm' a ep)
  · rcases hsb.2.2 e hm with h0 | ⟨hm', _⟩
    · rw [hst.1.2] at h0; cases h0
    · exact absurd hld (noLd e.1 hm' a ep)

private theorem tfsEpochLe_of_boundary (R : Reads) {ar ar1 ar2 : Arena}
    {st st1 st2 : certcheck_mach.MState} {roots : Slice opt_verify.seg.Loc} {en : Bool}
    {carry : alloc.vec.Vec (U32 × U8 × U32)} {saved : Slice opt_verify.seg.Loc}
    {v : alloc.vec.Vec (U32 × U32)} {T : alloc.vec.Vec U32}
    {G : alloc.vec.Vec (U32 × U64)} {Z : alloc.vec.Vec (U32 × I64)}
    {Mv : alloc.vec.Vec (U32 × U32 × U32)} {Pa : alloc.vec.Vec certcheck_mach.Past}
    (hst2_t : st2.terms = T) (hst2_g : st2.tags = G) (hst2_z : st2.sizes = Z)
    (recd : BeamcProofs.CertCheck.ApplyGcSpec.Recorded st1 v.val roots Mv Pa
      (fun m => BeamcProofs.CertCheck.ApplyGcSpec.SlotNameOf R ar1 st1 roots carry.val m ar2))
    (ch : BeamcProofs.CertCheck.Walk.Chain R ⟨alloc.vec.Vec.new _⟩ (ar, st) (ar1, st1))
    (hep1 : st1.epoch = st.epoch)
    (hcar : ∀ e ∈ carry.val, BeamcProofs.CertCheck.ApplyGcSpec.CarryOK R ar1 st1 en roots e ar2)
    (fg : BeamcProofs.CertCheck.ApplyGc.FreshGrow ar1 ar2)
    (hreg : ∀ j (hj : j < st1.regs.val.length) (hj' : j < v.val.length),
      BeamcProofs.CertCheck.ApplyGc.RegOK ar1 ar2 st1.epoch.val st1 en roots saved st1.regs.val[j] v.val[j])
    (hG : ∀ e ∈ G.val, (e ∈ st1.tags.val ∧ BeamcProofs.CertCheck.ApplyGc.Held ar2 st1.epoch.val (BeamcProofs.CertCheck.ApplyGc.ubS st1) v.val carry.val e.1) ∨
      ∃ ep' w sz, ep'.val = st1.epoch.val + 1 ∧ (ep', w, e.1) ∈ Mv.val ∧
        (∃ known, certcheck_mach.known_terms ar st = ok known ∧ (w, e.2, sz) ∈ known.val) ∧
        e.2 ≠ core.num.U64.MAX)
    (hT : ∀ e ∈ T.val, (e ∈ st1.terms.val ∧ BeamcProofs.CertCheck.ApplyGc.RootHeld ar2 roots v.val carry.val e) ∨
      ∃ ep' w tag sz, ep'.val = st1.epoch.val + 1 ∧ (ep', w, e) ∈ Mv.val ∧
        ∃ known, certcheck_mach.known_terms ar st = ok known ∧ (w, tag, sz) ∈ known.val)
    (hZ : ∀ e ∈ Z.val, (e ∈ st1.sizes.val ∧ BeamcProofs.CertCheck.ApplyGc.RootHeld ar2 roots v.val carry.val e.1) ∨
      ∃ ep' w tag, ep'.val = st1.epoch.val + 1 ∧ (ep', w, e.1) ∈ Mv.val ∧
        (∃ known, certcheck_mach.known_terms ar st = ok known ∧ (w, tag, e.2) ∈ known.val) ∧
        e.2 > 1#i64)
    (hep2 : st.epoch.val ≤ st2.epoch.val)
    (ht : TfsEpochLe ar st) (hbl : BeamcProofs.CertCheck.Region.RegionBelow st ar.nodes.val.length)
    (hMv : ∀ m ∈ st.moved.val, m.1.val ≤ st.epoch.val)
    (bm : BeamcProofs.CertCheck.SegStep.BelowM (ar, st))
    (hno2 : ar2.overflow = false) :
    TfsEpochLe ar2 st2 := by
  have eh1 := BeamcProofs.CertCheck.TagsWalk.step_facts (a := (ar, st)) (b := (ar1, st1)) ch.1
  have hno1 : ar1.overflow = false := BeamcProofs.CertCheck.LiveWalk.ovf_of_grows ⟨fg.1, fg.2.1⟩ hno2
  have bm1 : BeamcProofs.CertCheck.SegStep.BelowM (ar1, st1) := BeamcProofs.CertCheck.Walk.belowM_mono ch.1 bm
  have pre01 : ar.nodes.val <+: ar1.nodes.val := ch.1.1.1
  have pre : ar.nodes.val <+: ar2.nodes.val := pre01.trans fg.1
  have old : ∀ {i a ep}, i < ar.nodes.val.length → ar2.nodes.val[i]? = some (.Load a ep) →
      ar.nodes.val[i]? = some (.Load a ep) := fun hi hld => by
    cases h0 : ar.nodes.val[i]? with
    | none => rw [List.getElem?_eq_none_iff] at h0; omega
    | some nd =>
      have := prefix_getElem? pre h0; rw [hld] at this; cases this; rfl
  have not_new_mv : ∀ {ep' ww x a ep}, ep'.val = st1.epoch.val + 1 → (ep', ww, x) ∈ Mv.val →
      ar2.nodes.val[x.val]? ≠ some (.Load a ep) := by
    intro ep' ww x a ep hep' hm hld
    obtain ⟨-, nw, hnw, hall⟩ := recd
    rw [hnw] at hm
    rcases List.mem_append.mp hm with hold | hnew
    · have hle := hMv (ep', ww, x) (by rw [← eh1.2.1]; exact hold)
      dsimp only at hle; rw [hep1] at hep'; omega
    · rcases hall (ep', ww, x) hnew with hnm | hsm
      · obtain ⟨-, hne, j, hj, hj', h1, h2, -⟩ := hnm
        have hr := hreg j hj hj'
        rcases hr.2 with ⟨heq, -⟩ | hr2
        · exact hne (h1.symm.trans (heq.symm.trans h2))
        · dsimp only at h2; rw [← h2] at hld
          obtain ⟨_, hk⟩ := (hr2 hno2).2; rw [hk] at hld; cases hld
      · obtain ⟨-, -, -, hge, u, hu, -, hmem⟩ := hsm
        rcases hcar _ hmem with hc1 | hc2 | hc3 | ⟨-, -, -, -, hfr⟩
        · obtain ⟨e', he', heq, -⟩ := hc1.2.2.1 hno1
          have hlt := (bm1 e' he').2; rw [heq] at hlt
          exact absurd (Nat.lt_of_lt_of_le hlt (hge hno2)) (Nat.lt_irrefl _)
        · obtain ⟨r, -, -, hcsr⟩ := hc2.2.2.1
          have hlt : x.val < ar1.nodes.val.length := by
            have := (List.getElem?_eq_some_iff.mp (hcsr hno1)).1
            simpa [wArena] using this
          exact absurd (Nat.lt_of_lt_of_le hlt (hge hno2)) (Nat.lt_irrefl _)
        · obtain ⟨e', he', heq⟩ := hc3.2.2.2.1 hno1
          have hlt := (bm1 e' he').2; rw [heq] at hlt
          exact absurd (Nat.lt_of_lt_of_le hlt (hge hno2)) (Nat.lt_irrefl _)
        · obtain ⟨_, hk⟩ := (hfr hno2).2.2; rw [hk] at hld; cases hld
  refine ⟨fun t hm a ep hld => ?_, fun e hm a ep hld => ?_, fun e hm a ep hld => ?_⟩
  · rw [hst2_t] at hm
    rcases hT t hm with ⟨h1, -⟩ | ⟨ep', ww, _, _, hep', hmv, -⟩
    · have h0 : t ∈ st.terms.val := by rwa [ch.1.2.2.2.2.2.2.2.1] at h1
      exact le_trans (ht.1 t h0 a ep (old (hbl.2.1 t (by simpa [BeamcProofs.Ssa.deref_val] using h0)) hld)) hep2
    · exact absurd hld (not_new_mv hep' hmv)
  · rw [hst2_g] at hm
    rcases hG e hm with ⟨h1, -⟩ | ⟨ep', ww, _, hep', hmv, -, -⟩
    · have h0 : e ∈ st.tags.val := by rwa [eh1.1.1] at h1
      exact le_trans (ht.2.1 e h0 a ep (old (hbl.1 e (by simpa [BeamcProofs.Ssa.deref_val] using h0)) hld)) hep2
    · exact absurd hld (not_new_mv hep' hmv)
  · rw [hst2_z] at hm
    rcases hZ e hm with ⟨h1, -⟩ | ⟨ep', ww, _, hep', hmv, -, -⟩
    · have h0 : e ∈ st.sizes.val := by rwa [eh1.1.2] at h1
      exact le_trans (ht.2.2 e h0 a ep (old (hbl.2.2.1 e (by simpa [BeamcProofs.Ssa.deref_val] using h0)) hld)) hep2
    · exact absurd hld (not_new_mv hep' hmv)

private theorem tfsEpochLe_of_branch {ar ar' : Arena} {st st' : certcheck_mach.MState}
    {c : U32} {taken : Bool} (h : certcheck_mach.branch_facts ar st c taken = ok (ar', st'))
    (ht : TfsEpochLe ar st) : TfsEpochLe ar' st' := by
  have fin : ∀ t z tm crb,
      (∀ x ∈ tm.val, x ∈ st.terms.val ∨ certcheck_mach.is_field ar st x = ok true) →
      (∀ e ∈ t.val, e ∈ st.tags.val ∨ e.1 ∈ st.terms.val ∨ certcheck_mach.is_field ar st e.1 = ok true) →
      (∀ e ∈ z.val, e ∈ st.sizes.val ∨ e.1 ∈ st.terms.val) →
      (ok (ar, { st with tags := t, sizes := z, terms := tm, ctx_rem_bounds := crb }) : Result (Arena × certcheck_mach.MState)) = ok (ar', st') →
      TfsEpochLe ar' st' := by
    intro t z tm crb htm htg hsz heq
    have e := Result.ok_injective heq; simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    have field_ep : ∀ {x a ep}, certcheck_mach.is_field ar st x = ok true →
        ar.nodes.val[x.val]? = some (.Load a ep) → ep.val ≤ st.epoch.val := by
      intro x a ep hf hld
      obtain ⟨_, _, _, hld', -⟩ := BeamcProofs.CertCheck.NameField.isField_cases hf
      rw [hld'] at hld; cases hld; exact le_rfl
    refine ⟨fun x hm a ep hld => ?_, fun e hm a ep hld => ?_, fun e hm a ep hld => ?_⟩
    · rcases htm x hm with h0 | hf
      · exact ht.1 x h0 a ep hld
      · exact field_ep hf hld
    · rcases htg e hm with h0 | h0 | hf
      · exact ht.2.1 e h0 a ep hld
      · exact ht.1 e.1 h0 a ep hld
      · exact field_ep hf hld
    · rcases hsz e hm with h0 | h0
      · exact ht.2.2 e h0 a ep hld
      · exact ht.1 e.1 h0 a ep hld
  have triv : (ok (ar, st) : Result (Arena × certcheck_mach.MState)) = ok (ar', st') → TfsEpochLe ar' st' :=
    fun e => fin st.tags st.sizes st.terms st.ctx_rem_bounds (fun _ h => .inl h) (fun _ h => .inl h) (fun _ h => .inl h) e
  have ugeLoad : ∀ {a e : U32} {size_off : I64} {k : U64},
      (do
        let (b, off) ← certcheck_mach.base_off ar a
        if e = st.epoch then
          if off = size_off then
            let s := alloc.vec.Vec.deref st.ctx_slots
            let b1 ← certcheck_mach.contains s b
            if b1 then
              let b2 ← certcheck_mach.mem_unmodified_base_off ar st b size_off 8#u8
              if b2 then
                let v ← alloc.vec.Vec.push st.ctx_rem_bounds (b, st.epoch, k)
                ok (ar, { st with ctx_rem_bounds := v })
              else ok (ar, st)
            else ok (ar, st)
          else ok (ar, st)
        else ok (ar, st)) = ok (ar', st') → TfsEpochLe ar' st' := by
    intro a e size_off k hu
    obtain ⟨⟨b, off⟩, -, hu⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hu
    split at hu
    · change (if off = size_off then _ else _) = ok (ar', st') at hu
      split at hu
      · obtain ⟨b1, -, hu⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hu
        split at hu
        · obtain ⟨b2, -, hu⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hu
          split at hu
          · obtain ⟨v, -, hu⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hu
            exact fin st.tags st.sizes st.terms v (fun _ h => .inl h) (fun _ h => .inl h) (fun _ h => .inl h) hu
          · exact triv hu
        · exact triv hu
      · exact triv hu
    · exact triv hu
  unfold certcheck_mach.branch_facts at h
  obtain ⟨n, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  cases n
  case SetCC cc p q =>
    obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    obtain ⟨eq, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    obtain ⟨uge, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    cases eq
    · simp only [Bool.false_eq_true, ↓reduceIte] at h
      cases uge
      · simp only [Bool.false_eq_true, ↓reduceIte] at h; exact triv h
      · simp only [↓reduceIte] at h
        obtain ⟨n1, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
        cases n1
        case Imm k =>
          dsimp only at h
          obtain ⟨flag, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
          obtain ⟨i2, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
          obtain ⟨i3, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
          obtain ⟨size_off, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
          split at h
          · obtain ⟨n2, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
            cases n2
            case Load a e => exact ugeLoad h
            all_goals exact triv h
          · exact triv h
        all_goals exact triv h
    simp only [↓reduceIte] at h
    obtain ⟨n1, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    cases n1
    case Imm k =>
      cases uge
      case true =>
        simp only [↓reduceIte] at h
        obtain ⟨flag, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
        obtain ⟨i2, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
        obtain ⟨i3, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
        obtain ⟨size_off, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
        split at h
        · obtain ⟨n2, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
          cases n2
          case Load a e => exact ugeLoad h
          all_goals exact triv h
        · exact triv h
      case false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨n2, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      cases n2
      case And x y =>
        dsimp only at h
        obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
        obtain ⟨⟨w, m⟩, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
        obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
        obtain ⟨b1, hb1, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
        cases b1
        · simp only [Bool.false_eq_true, ↓reduceIte] at h; exact triv h
        simp only [↓reduceIte] at h
        have hw_ok : ∀ {a ep}, ar.nodes.val[w.val]? = some (.Load a ep) → ep.val ≤ st.epoch.val := by
          intro a ep hld
          rcases (BeamcProofs.CertCheck.CmpOperands.known_cases hb1).2 with h0 | hf | hi | hl
          · exact ht.1 w h0 a ep hld
          · obtain ⟨_, _, _, hld', -⟩ := BeamcProofs.CertCheck.NameField.isField_cases hf
            rw [hld'] at hld; cases hld; exact le_rfl
          · exfalso; unfold certcheck_mach.is_immediate_term at hi
            obtain ⟨n0, hn0, hi⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hi
            have hn0' := BeamcProofs.CertCheck.ArenaOk.get_ok hn0
            rw [hld] at hn0'; cases hn0'; cases Result.ok_injective hi
          · exfalso; obtain ⟨_, hlit⟩ := BeamcProofs.CertCheck.CmpOperands.literal_leaf hl
            rw [hld] at hlit; cases hlit
        have nfArm : ∀ {tag : U64},
            (do
              let st1 ← certcheck_mach.name_field ar st w
              let v ← alloc.vec.Vec.push st.tags (w, tag)
              ok (ar, { st with tags := v, terms := st1.terms })) = ok (ar', st') →
            TfsEpochLe ar' st' := by
          intro tag harm
          obtain ⟨st1, h1, harm⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp harm
          obtain ⟨tm, rfl, g⟩ := BeamcProofs.CertCheck.NameField.nameField_grown h1
          obtain ⟨v, hv, harm⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp harm
          have e := Result.ok_injective harm; simp only [Prod.mk.injEq] at e
          obtain ⟨rfl, rfl⟩ := e
          have hv_eq := BeamcProofs.Ssa.push_ok _ _ _ hv
          have htm_sub : ∀ z ∈ tm.val, z ∈ st.terms.val ∨ certcheck_mach.is_field ar st z = ok true := by
            rcases g with rfl | ⟨hw_eq, hif, -, -⟩
            · exact fun _ hz => .inl hz
            · intro z hz; rw [hw_eq, List.mem_append, List.mem_singleton] at hz
              exact hz.imp id fun e => e ▸ hif
          refine ⟨fun x hm a ep hld => ?_, fun e hm a ep hld => ?_, fun e hm a ep hld => ht.2.2 e hm a ep hld⟩
          · rcases htm_sub x hm with h0 | hf
            · exact ht.1 x h0 a ep hld
            · obtain ⟨_, _, _, hld', -⟩ := BeamcProofs.CertCheck.NameField.isField_cases hf
              rw [hld'] at hld; cases hld; exact le_rfl
          · rw [hv_eq, List.mem_append, List.mem_singleton] at hm
            rcases hm with h0 | rfl
            · exact ht.2.1 e h0 a ep hld
            · exact hw_ok hld
        split at h
        · exact nfArm h
        · split at h
          · exact nfArm h
          · exact triv h
      case Load a e =>
        dsimp only at h
        obtain ⟨⟨w, off⟩, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
        change (if off = (-2)#i64 then _ else _) = ok (ar', st') at h
        rcases ite_eq_iff.mp h with ⟨-, h⟩ | ⟨-, h⟩
        · rcases ite_eq_iff.mp h with ⟨-, h⟩ | ⟨-, h⟩
          · obtain ⟨b, hb, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
            rcases ite_eq_iff.mp h with ⟨-, h⟩ | ⟨-, h⟩
            · try dsimp only at h
              obtain ⟨i1, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
              rcases ite_eq_iff.mp h with ⟨-, h⟩ | ⟨-, h⟩
              · obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
                rcases ite_eq_iff.mp h with ⟨-, h⟩ | ⟨-, h⟩
                · exact triv h
                obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
                obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
                obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
                obtain ⟨v, hv, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
                have hbw : w ∈ st.terms.val := by
                  have := BeamcProofs.CertCheck.ApplySrcProjs.contains_true_mem hb
                  simpa [BeamcProofs.Ssa.deref_val] using this
                have hv_eq := BeamcProofs.Ssa.push_ok _ _ _ hv
                exact fin st.tags v st.terms st.ctx_rem_bounds
                  (fun _ hz => .inl hz) (fun _ hz => .inl hz)
                  (fun e he => by
                    rw [hv_eq, List.mem_append, List.mem_singleton] at he
                    rcases he with h0 | rfl
                    · exact .inl h0
                    · exact .inr hbw) h
              · exact triv h
            · exact triv h
          · exact triv h
        · exact triv h
      all_goals exact triv h
    all_goals exact triv h
  all_goals exact triv h

private theorem tfsEpochLe_of_applyGc (R : Reads) {ar arF : Arena}
    {st stF : certcheck_mach.MState} {roots kept : Slice opt_verify.seg.Loc} {room : U32}
    {en : Bool} (h : certcheck_mach.apply_gc ar st roots kept room en = ok (true, arF, stF))
    (ht : TfsEpochLe ar st) (hbl : BeamcProofs.CertCheck.Region.RegionBelow st ar.nodes.val.length)
    (hMv : ∀ m ∈ st.moved.val, m.1.val ≤ st.epoch.val)
    (bm : BeamcProofs.CertCheck.SegStep.BelowM (ar, st))
    (hno : arF.overflow = false) :
    TfsEpochLe arF stF := by
  obtain ⟨saved, ar1, st1, ar2, st2, out⟩ :=
    BeamcProofs.CertCheck.ApplyGcSpec.apply_gc_spec (lits := ⟨alloc.vec.Vec.new _⟩) R h
  obtain ⟨sv, carry, v, ep, er, T, G, Z, Mv, Pa, C, -, -, hst2, ⟨-, recd⟩, ch, hep1, -, hcar, fg, -, hreg,
    hG, hT, hZ, -, -, -, hfin⟩ := out
  have hno2 : ar2.overflow = false := by
    rcases hfin with ⟨rfl, _⟩ | ⟨-, -, _, _, hg, -, rfl⟩
    · exact hno
    · exact BeamcProofs.CertCheck.LiveWalk.ovf_of_grows (BeamcProofs.CertCheck.Rebuild.reg_get_holds hg).1.1 hno
  have hep_le : st.epoch.val ≤ st2.epoch.val := by
    have := BeamcProofs.CertCheck.WalkEpoch.applyGc_epoch R h
    rcases hfin with ⟨_, rfl⟩ | ⟨-, -, _, _, hg, -, rfl⟩
    · omega
    · rw [(BeamcProofs.CertCheck.Rebuild.reg_get_holds hg).1.2.2.2.2.1] at this; omega
  have ht2 := tfsEpochLe_of_boundary R (by rw [hst2]) (by rw [hst2]) (by rw [hst2])
    recd ch hep1 hcar fg hreg hG hT hZ hep_le ht hbl hMv bm hno2
  rcases hfin with ⟨rfl, rfl⟩ | ⟨-, -, _, _, hg, -, rfl⟩
  · exact ht2
  · have hs := (BeamcProofs.CertCheck.Rebuild.reg_get_holds hg).1
    have hpre := hs.1.1
    have hst_t := hs.2.2.2.2.2.2.2.1
    have hst_g := (BeamcProofs.CertCheck.TagsWalk.step_facts hs).1.1
    have hst_z := (BeamcProofs.CertCheck.TagsWalk.step_facts hs).1.2
    have hst_e := hs.2.2.2.2.1
    have hno_new : ∀ {i a ep}, ar2.nodes.val.length ≤ i → arF.nodes.val[i]? = some (.Load a ep) →
        False := by
      intro i a ep hge hld
      have hld_none : ∀ {nd}, arF.nodes.val[i]? = some nd →
          (∀ k, nd ≠ .Load k ep) := fun hnd => by
        unfold certcheck_mach.reg_get at hg
        obtain ⟨_, -, hg⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hg
        have ins : ∀ {a0 : Arena} {s0 : certcheck_mach.MState} {j : Usize} {rr : U32},
            (do let (x1, ar1) ← ssa_sym.sym.Arena.impl.fresh a0
                let v1 ← certcheck_word.insert_pair s0.regs j (rr, x1)
                ok (x1, ar1, { s0 with regs := v1 })) = ok (_, arF, stF) →
            arF.nodes.val[i]? = some (.Load a ep) → a0.nodes.val.length ≤ i → False := by
          intro a0 s0 j hi hld' hge'
          obtain ⟨⟨x1, ar1⟩, hf, hi⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hi
          obtain ⟨v1, -, hi⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hi
          have e := Result.ok_injective hi; simp only [Prod.mk.injEq] at e
          obtain ⟨rfl, -, -⟩ := e
          have ⟨_, _, hfv⟩ := BeamcProofs.CertCheck.Rebuild.fresh_grow hf
          rcases hfv i (.Load a ep) hld' with ⟨_, h0⟩ | ⟨_, _, hk⟩
          · rw [List.getElem?_eq_none_iff.mpr hge'] at h0; cases h0
          · cases hk
        split at hg
        · obtain ⟨⟨k, _⟩, -, hg⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hg
          split at hg
          · have e := Result.ok_injective hg; simp only [Prod.mk.injEq] at e
            obtain ⟨-, rfl, -⟩ := e
            rw [List.getElem?_eq_none_iff.mpr hge] at hld; cases hld
          · exact ins hg hld hge
        · exact ins hg hld hge
      exact hld_none hld a rfl
    have hstep_ep : ∀ {i a ep}, arF.nodes.val[i]? = some (.Load a ep) →
        (∃ nd, ar2.nodes.val[i]? = some nd) → ar2.nodes.val[i]? = some (.Load a ep) := by
      intro i a ep hld ⟨nd, hnd⟩
      have := prefix_getElem? hpre hnd; rw [hld] at this; cases this; rfl
    refine ⟨fun t hm a ep hld => ?_, fun e hm a ep hld => ?_, fun e hm a ep hld => ?_⟩
    · by_cases hlt : t.val < ar2.nodes.val.length
      · rw [hst_e]; rw [hst_t] at hm
        exact ht2.1 t hm a ep (hstep_ep hld (List.getElem?_eq_some_iff.mp (List.getElem?_eq_getElem hlt)).imp fun _ h => h)
      · exact (hno_new (Nat.le_of_not_lt hlt) hld).elim
    · by_cases hlt : e.1.val < ar2.nodes.val.length
      · rw [hst_e]; rw [hst_g] at hm
        exact ht2.2.1 e hm a ep (hstep_ep hld (List.getElem?_eq_some_iff.mp (List.getElem?_eq_getElem hlt)).imp fun _ h => h)
      · exact (hno_new (Nat.le_of_not_lt hlt) hld).elim
    · by_cases hlt : e.1.val < ar2.nodes.val.length
      · rw [hst_e]; rw [hst_z] at hm
        exact ht2.2.2 e hm a ep (hstep_ep hld (List.getElem?_eq_some_iff.mp (List.getElem?_eq_getElem hlt)).imp fun _ h => h)
      · exact (hno_new (Nat.le_of_not_lt hlt) hld).elim

private theorem tfsEpochLe_of_iter (R : Reads) {s : opt_verify.seg.Segment} {choices : Slice U32}
    {y y' : WState} (hi : Iter s choices y y')
    (nobad : y'.2.2.2.2 = false → ∀ k, y'.2.2.2.1 ≠ certcheck_mach.Ev.Bad k)
    (ht : TfsEpochLe y.1 y.2.1) (hbl : BeamcProofs.CertCheck.Region.RegionBelow y.2.1 y.1.nodes.val.length)
    (hMv : ∀ m ∈ y.2.1.moved.val, m.1.val ≤ y.2.1.epoch.val)
    (bm : BeamcProofs.CertCheck.SegStep.BelowM (y.1, y.2.1))
    (hno : y'.1.overflow = false) :
    TfsEpochLe y'.1 y'.2.1 := by
  have hr := BeamcProofs.RouteB.Checker.Walk.iter_running hi
  obtain ⟨ar, st, cur, ev, run⟩ := y
  obtain ⟨ar', st', cur', ev', run'⟩ := y'
  simp only at hr ht hbl hMv bm hno ⊢
  subst hr
  unfold Iter at hi
  rcases hs : s.steps.val[cur.step.val]? with _ | stp
  · obtain ⟨rfl, rfl⟩ := BeamcProofs.CertCheck.CutWalk.iter_nostep hi hs
    exact ht
  · rcases BeamcProofs.CertCheck.TagsWalk.iter_facts R s choices stp hi hs nobad with
      ⟨-, ⟨hrec, hfk⟩ | ⟨roots, kept, room, en, -, happ⟩⟩ | ⟨-, _, _, _, _, _, _, _, _, hsub, hbf⟩
    · have hst := BeamcProofs.CertCheck.TagsWalk.iter_step_of_not_gc_not_branch R s choices stp hi hs nobad
      exact tfsEpochLe_of_step hst ht hst.2.2.2.2.2.2.2.1 hbl
    · exact tfsEpochLe_of_applyGc R happ ht hbl hMv bm hno
    · have hss := (BeamcProofs.CertCheck.Walk.substS R hsub).1
      have ht1 := tfsEpochLe_of_step hss ht hss.2.2.2.2.2.2.2.1 hbl
      exact tfsEpochLe_of_branch hbf ht1

private theorem tfsEpochLe_of_barParts_lt (R : Reads) {ar arB : Arena}
    {seg : opt_verify.seg.Segment} {st stB : certcheck_mach.MState}
    {ps : certcheck_mach.path_check.P} {cur cur2 : certcheck_mach.Cursor} {step : U32}
    {vals res terms : alloc.vec.Vec U32} {ar1 : Arena}
    (bp : BeamcProofs.CertCheck.EventBarrier.BarParts ar seg st ps cur step vals ar1 res terms arB stB cur2)
    (ht : TfsEpochLe ar st) (hbl : BeamcProofs.CertCheck.Region.RegionBelow st ar.nodes.val.length)
    (hMv : ∀ m ∈ st.moved.val, m.1.val ≤ st.epoch.val)
    (bm : BeamcProofs.CertCheck.SegStep.BelowM (ar, st))
    (hnoB : arB.overflow = false) :
    TfsEpochLe arB stB ∧
    (∀ e ∈ stB.tags.val, ∀ a', arB.nodes.val[e.1.val]? ≠ some (.Load a' stB.epoch)) ∧
    (∀ e ∈ stB.sizes.val, ∀ a', arB.nodes.val[e.1.val]? ≠ some (.Load a' stB.epoch)) := by
  obtain ⟨-, l1, -, hf, -⟩ := bp
  obtain ⟨st1, hf, cs, rfl⟩ := hf
  have hlt_ep : st.epoch.val < st1.epoch.val := by
    have := BeamcProofs.CertCheck.WalkEpoch.finishBarrier_epoch R hf; omega
  have hstep_ep : ∀ {ar1' : Arena} {st1' : certcheck_mach.MState}
      (hs : BeamcProofs.CertCheck.Coh.Step (ar, st) (ar1', st1')),
      TfsEpochLe ar1' st1' := fun hs =>
    tfsEpochLe_of_step hs ht hs.2.2.2.2.2.2.2.1 hbl
  have ht1 : TfsEpochLe arB st1 := by
    unfold certcheck_mach.finish_barrier at hf
    obtain ⟨_, -, hf⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hf
    obtain ⟨⟨arA, stA⟩, hfl, hf⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hf
    obtain ⟨_, -, hf⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hf
    obtain ⟨b, -, hf⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hf
    obtain ⟨stG, hbg, hf⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hf
    have hst1 := Result.ok_injective hf
    subst hst1
    have hbl1 : BeamcProofs.CertCheck.Region.RegionBelow st ar1.nodes.val.length :=
      fun e he => lt_of_lt_of_le (hbl e he) l1.1.length_le
    have htA : TfsEpochLe arA stA := by
      have hss := BeamcProofs.CertCheck.CutWalk.finishBarrierLoop2_step hfl
      exact tfsEpochLe_of_step hss
        ⟨fun t hm a ep hld => ht.1 t hm a ep (by
            cases h0 : ar.nodes.val[t.val]? with
            | none => rw [List.getElem?_eq_none_iff] at h0; exact absurd (hbl.2.1 t (by simpa [BeamcProofs.Ssa.deref_val] using hm)) (by omega)
            | some nd => have := prefix_getElem? l1.1 h0; rw [hld] at this; cases this; rfl),
          fun e hm a ep hld => ht.2.1 e hm a ep (by
            cases h0 : ar.nodes.val[e.1.val]? with
            | none => rw [List.getElem?_eq_none_iff] at h0; exact absurd (hbl.1 e (by simpa [BeamcProofs.Ssa.deref_val] using hm)) (by omega)
            | some nd => have := prefix_getElem? l1.1 h0; rw [hld] at this; cases this; rfl),
          fun e hm a ep hld => ht.2.2 e hm a ep (by
            cases h0 : ar.nodes.val[e.1.val]? with
            | none => rw [List.getElem?_eq_none_iff] at h0; exact absurd (hbl.2.2.1 e (by simpa [BeamcProofs.Ssa.deref_val] using hm)) (by omega)
            | some nd => have := prefix_getElem? l1.1 h0; rw [hld] at this; cases this; rfl)⟩
        hss.2.2.2.2.2.2.2.1 hbl1
    have hnoA : arA.overflow = false := by
      have := (BeamcProofs.CertCheck.CutWalk.finishBarrierLoop2_step hfl).1.2
      cases h0 : arA.overflow
      · rfl
      · exfalso
        have := BeamcProofs.CertCheck.WalkEpoch.barrierGcStep_grows R hbg
        rw [this.2 h0] at hnoB; cases hnoB
    unfold certcheck_mach.barrier_gc_step at hbg
    split at hbg
    · obtain ⟨_, -, hbg⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hbg
      split at hbg
      · obtain ⟨_, -, hbg⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hbg
        split at hbg
        swap
        · have e := Result.ok_injective hbg; simp only [Prod.mk.injEq] at e; cases e.1
        obtain ⟨sv, -, hbg⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hbg
        rcases BeamcProofs.CertCheck.ApplyGcSpec.gc_boundary_spec
            (lits := ⟨alloc.vec.Vec.new _⟩) R hbg with
          ⟨ho, -, -⟩ | ⟨carry, okb, arA1, stA1, ho, bout⟩
        · cases ho
        · cases okb with
          | true =>
            obtain ⟨v, T, G, Z, Mv, Pa, C, hst2, ⟨-, recd⟩, ch, hep1, -, hcar, fg, -, hreg,
              hG, hT, hZ, -⟩ := bout
            have hblA := BeamcProofs.CertCheck.Walk.regionBelow_mono
              (BeamcProofs.CertCheck.CutWalk.finishBarrierLoop2_step hfl) hbl1
            have bmA := BeamcProofs.CertCheck.Walk.belowM_mono
              (BeamcProofs.CertCheck.CutWalk.finishBarrierLoop2_step hfl)
              (fun e he => ⟨lt_of_lt_of_le (bm e he).1 l1.1.length_le, lt_of_lt_of_le (bm e he).2 l1.1.length_le⟩)
            have hMvA : ∀ m ∈ stA.moved.val, m.1.val ≤ stA.epoch.val := by
              have sf := BeamcProofs.CertCheck.TagsWalk.step_facts (BeamcProofs.CertCheck.CutWalk.finishBarrierLoop2_step hfl)
              rw [sf.2.1, (BeamcProofs.CertCheck.CutWalk.finishBarrierLoop2_step hfl).2.2.2.2.1]; exact hMv
            exact tfsEpochLe_of_boundary R (by rw [hst2]) (by rw [hst2]) (by rw [hst2])
              ⟨recd.1, recd.2.choose, recd.2.choose_spec.1, fun m hm =>
                (recd.2.choose_spec.2 m hm).imp id And.right⟩
              ch hep1 (hcar rfl) fg hreg hG hT hZ (le_of_lt (by rw [← (BeamcProofs.CertCheck.CutWalk.finishBarrierLoop2_step hfl).2.2.2.2.1]; exact hlt_ep))
              htA hblA hMvA bmA hnoB
          | false => simp only [Bool.false_eq_true, ↓reduceIte] at ho; cases ho
      · obtain ⟨_, -, hbg⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hbg
        split at hbg
        · obtain ⟨_, -, hbg⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hbg
          have e := Result.ok_injective hbg; simp only [Prod.mk.injEq] at e
          obtain ⟨-, rfl, rfl⟩ := e; exact htA
        · have e := Result.ok_injective hbg; simp only [Prod.mk.injEq] at e; cases e.1
    · have e := Result.ok_injective hbg; simp only [Prod.mk.injEq] at e; cases e.1
  have hlt_ep_strong : ∀ {i a ep}, (i ∈ st1.tags.val.map Prod.fst ∨ i ∈ st1.sizes.val.map Prod.fst) →
      arB.nodes.val[i.val]? ≠ some (.Load a ep) ∨ ep.val < st1.epoch.val := by
    intro i a ep hm
    by_contra h
    push_neg at h
    rcases hm with htg | hsz
    · obtain ⟨e, he, rfl⟩ := List.mem_map.mp htg
      have := ht1.2.1 e he a ep h.1; omega
    · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hsz
      have := ht1.2.2 e he a ep h.1; omega
  exact ⟨ht1,
    fun e he a' hld => by
      have := hlt_ep_strong (.inl (List.mem_map_of_mem he))
      rcases this with hn | hlt
      · exact hn hld
      · omega,
    fun e he a' hld => by
      have := hlt_ep_strong (.inr (List.mem_map_of_mem he))
      rcases this with hn | hlt
      · exact hn hld
      · omega⟩

private theorem tfsEpochLe_of_walkRun (R : Reads) (gcG : GcGrows) {s : opt_verify.seg.Segment}
    {choices : Slice U32} {x0 : WState} {ps0 : certcheck_mach.path_check.P}
    {n : Nat} {y : WState} {ps : certcheck_mach.path_check.P}
    (hw : WalkRun s choices x0 ps0 n y ps)
    (hy : y.2.2.2.2 = true ∨ ∀ k, y.2.2.2.1 = .Bad k → k = opt_verify.VALID)
    (ht0 : TfsEpochLe x0.1 x0.2.1)
    (hbl0 : BeamcProofs.CertCheck.Region.RegionBelow x0.2.1 x0.1.nodes.val.length)
    (hup0 : BeamcProofs.CertCheck.MovedRec.UpTo x0.2.1)
    (bm0 : BeamcProofs.CertCheck.SegStep.BelowM (x0.1, x0.2.1))
    (hpw0 : ∀ q ∈ ps0.src_proj_words.val, q.2.val < x0.1.nodes.val.length)
    (hno : y.1.overflow = false) :
    TfsEpochLe y.1 y.2.1 ∧
    BeamcProofs.CertCheck.Region.RegionBelow y.2.1 y.1.nodes.val.length ∧
    BeamcProofs.CertCheck.MovedRec.UpTo y.2.1 ∧
    BeamcProofs.CertCheck.SegStep.BelowM (y.1, y.2.1) ∧
    (∀ q ∈ ps.src_proj_words.val, q.2.val < y.1.nodes.val.length) := by
  induction hw with
  | refl => exact ⟨ht0, hbl0, hup0, bm0, hpw0⟩
  | @iter n y z ps hw hi ih =>
    have hrun := BeamcProofs.RouteB.Checker.Walk.iter_running hi
    have hv : z.2.2.2.2 = false → ∀ k, z.2.2.2.1 = .Bad k → k = opt_verify.VALID := by
      intro hf k hk
      rcases hy with hy | hy
      · simp only at hy; rw [hy] at hf; cases hf
      · exact hy k hk
    have hnoY : y.1.overflow = false := by
      rcases y with ⟨ar, st, cur, ev, run⟩
      rcases z with ⟨ar', st', cur', ev', run'⟩
      simp only at hrun
      subst hrun
      unfold Iter at hi
      rcases hs : s.steps.val[cur.step.val]? with _ | stp
      · obtain ⟨rfl, rfl⟩ := BeamcProofs.CertCheck.CutWalk.iter_nostep hi hs
        exact hno
      · have g := BeamcProofs.CertCheck.InArenaWalk.iter_grows_v R s choices stp hi hs hv
          (fun roots kept room en arF stF hg => gcG.1 _ _ _ _ roots kept room en hg)
        exact BeamcProofs.CertCheck.LiveWalk.ovf_of_grows g.1 hno
    obtain ⟨htY, hblY, hupY, bmY, hpwY⟩ := ih (.inl hrun) hnoY
    have nobad : z.2.2.2.2 = false → ∀ k, z.2.2.2.1 ≠ .Bad k := by
      intro hf k hk
      have := hv hf k hk
      subst this
      exact BeamcProofs.CertCheck.CutWalk.iter_no_valid_bad hi hf hk
    have htZ := tfsEpochLe_of_iter R hi nobad htY hblY hupY.1 bmY hno
    have hupZ := (BeamcProofs.CertCheck.MovedRec.run_later R
      (BeamcProofs.CertCheck.WalkRecord.rtg_of_walkRun (.iter hw hi)) hy).2 hup0
    have gYZ : Grow (y.1, y.2.1) (z.1, z.2.1) := by
      rcases y with ⟨ar, st, cur, ev, run⟩
      rcases z with ⟨ar', st', cur', ev', run'⟩
      simp only at hrun
      subst hrun
      exact BeamcProofs.CertCheck.WalkPrefix.iter_grow_v R s choices hi hv
        (fun roots kept room en arF stF hg => gcG.1 _ _ _ _ roots kept room en hg)
    have hblZ : BeamcProofs.CertCheck.Region.RegionBelow z.2.1 z.1.nodes.val.length :=
      BeamcProofs.CertCheck.Walk.regionBelow_mono gYZ hblY
    have bmZ : BeamcProofs.CertCheck.SegStep.BelowM (z.1, z.2.1) :=
      BeamcProofs.CertCheck.Walk.belowM_mono gYZ bmY
    have hpwZ : ∀ q ∈ ps.src_proj_words.val, q.2.val < z.1.nodes.val.length :=
      fun q hq => lt_of_lt_of_le (hpwY q hq) gYZ.1.length_le
    exact ⟨htZ, hblZ, hupZ, bmZ, hpwZ⟩
  | @event n ar st cur ev ps ar2 st2 ps1 cur2 hw hte ih =>
    have hnoY : ar.overflow = false :=
      BeamcProofs.CertCheck.LiveWalk.ovf_of_grows (tgt_event_grow (barGrows gcG) hte).1 hno
    obtain ⟨htY, hblY, hupY, bmY, hpwY⟩ := ih (.inr fun _ hk => by cases hk) hnoY
    have hupZ := (BeamcProofs.CertCheck.MovedRec.run_later R
      (BeamcProofs.CertCheck.WalkRecord.rtg_of_walkRun (.event hw hte)) (.inl rfl)).2 hup0
    cases ev with
    | Barrier step op imm args =>
      obtain ⟨vals, ar1, res, terms, arB, stB, psMid, psAsp, bp, -, hasp, -⟩ := barrier_bar hte
      obtain ⟨hpreB2, hovB2, ⟨tsA, tgA, szA, hst2A⟩, -⟩ :=
        BeamcProofs.CertCheck.CutWalk.apply_src_projs_fields hasp
      have hnoB : arB.overflow = false :=
        BeamcProofs.CertCheck.LiveWalk.ovf_of_grows ⟨hpreB2, hovB2⟩ hno
      obtain ⟨htB, -, -⟩ := tfsEpochLe_of_barParts_lt R bp htY hblY hupY.1 bmY hnoB
      have g2 : Grow (ar, st) (ar2, st2) := tgt_event_grow (barGrows gcG) hte
      have hbl2 : BeamcProofs.CertCheck.Region.RegionBelow st2 ar2.nodes.val.length :=
        BeamcProofs.CertCheck.Walk.regionBelow_mono g2 hblY
      have bm2 : BeamcProofs.CertCheck.SegStep.BelowM (ar2, st2) :=
        BeamcProofs.CertCheck.Walk.belowM_mono g2 bmY
      have hpwMid : psMid.src_proj_words.val = [] := by
        obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -⟩ := True.intro
        exact (BeamcProofs.CertCheck.EventBarrier.tgtEvent_barrier_psMid hte)
      have hblB : BeamcProofs.CertCheck.Region.RegionBelow stB arB.nodes.val.length := by
        have h1 : ∀ {i}, i ∈ st2.tags.val.map Prod.fst → i.val < arB.nodes.val.length := by
          intro i hi; exact absurd rfl (by rfl)
        exact BeamcProofs.CertCheck.Walk.regionBelow_mono (BeamcProofs.CertCheck.LiveWalk.grows_trans bp.2.1.1 ⟨List.prefix_refl _, id⟩) hblY
      have ht2 := tfsEpochLe_of_applySrcProjs hasp hno hpwMid htB hblB
      exact ⟨ht2, hbl2, hupZ, bm2, fun q hq => by
        have := BeamcProofs.CertCheck.ApplySrcProjs.apply_src_projs_tts hasp hno
          (fun t hm => hblB.2.1 t (by simpa [BeamcProofs.Ssa.deref_val] using hm))
          (fun q' hq' => by rw [hpwMid] at hq'; cases hq')
        exact lt_of_lt_of_le (by omega) le_rfl⟩
    | Branch step cond taken =>
      unfold certcheck_mach.path_check.tgt_event at hte; simp only at hte
      peel_bind hte as l; peel_bind hte as v
      ok_inj hte; obtain ⟨-, rfl, rfl, rfl, -⟩ := hte
      exact ⟨htY, hblY, hupZ, bmY, hpwY⟩
    | Fails step fails failed =>
      unfold certcheck_mach.path_check.tgt_event at hte; simp only at hte
      peel_bind hte as l; peel_bind hte as v
      rw [ite_eq_iff] at hte
      rcases hte with ⟨-, hte⟩ | ⟨-, hte⟩ <;>
        (ok_inj hte; obtain ⟨-, rfl, rfl, rfl, -⟩ := hte; exact ⟨htY, hblY, hupZ, bmY, hpwY⟩)
    | Gc _ =>
      unfold certcheck_mach.path_check.tgt_event at hte; try simp only at hte
      peel_bind hte as ep; peel_bind hte as L; peel_bind hte as v1; peel_bind hte as l
      peel_bind hte as b; peel_bind hte as v; peel_bind hte as prev; peel_bind hte as now; peel_bind hte as v3
      ok_inj hte; obtain ⟨-, rfl, rfl, rfl, -⟩ := hte
      exact ⟨htY, hblY, hupZ, bmY, hpwY⟩
    | End _ e =>
      unfold certcheck_mach.path_check.tgt_event at hte; simp only at hte
      ok_inj hte; obtain ⟨-, rfl, rfl, rfl, -⟩ := hte
      exact ⟨htY, hblY, hupZ, bmY, hpwY⟩
    | Bad x =>
      unfold certcheck_mach.path_check.tgt_event at hte; simp only at hte
      ok_inj hte; obtain ⟨-, rfl, rfl, rfl, -⟩ := hte
      exact ⟨htY, hblY, hupZ, bmY, hpwY⟩

private theorem tfsEpochLe_of_tgtAt (R : Reads) (gcG : GcGrows) {X : CutCtx World}
    {pi ci : Usize} {ar0 : Arena} {w0 : U64} {i : Nat} {y : WState}
    {psT : certcheck_mach.path_check.P} {lits : certcheck_word.Lits}
    (ht : TgtAt X pi ci ar0 w0 i y psT lits)
    (hy : y.2.2.2.2 = true) (hno : y.1.overflow = false)
    (hbl0 : BeamcProofs.CertCheck.Region.RegionBelow y.2.1 y.1.nodes.val.length)
    (bm0 : BeamcProofs.CertCheck.SegStep.BelowM (y.1, y.2.1)) :
    TfsEpochLe y.1 y.2.1 := by
  unfold TgtAt at ht
  obtain ⟨hpc, hpx, hsg, w1, ar3, st0, stM, env, rd, ar4, br, bf, tr, sp, ar4s, st2s, ps0, al,
    hsr, -, -, -, hsm, -, -, hasp, hw⟩ := ht
  have ⟨p4s, o4s, -, ⟨ws0, hps0⟩⟩ := BeamcProofs.CertCheck.CutWalk.apply_src_projs_fields hasp
  have gRun := walkRun_grow R gcG (barGrows gcG) hw (.inl hy)
  have hno4s : ar4s.overflow = false := BeamcProofs.CertCheck.LiveWalk.ovf_of_grows gRun.1 hno
  have hno4 : ar4.overflow = false := BeamcProofs.CertCheck.LiveWalk.ovf_of_grows ⟨p4s, o4s⟩ hno4s
  have hno3 : ar3.overflow = false := by
    have ⟨p34, o34⟩ := BeamcProofs.CertCheck.StartGrows.start_to_srcMust hsr hsm
    exact BeamcProofs.CertCheck.LiveWalk.ovf_of_grows ⟨p34, o34⟩ hno4
  have htM : TfsEpochLe ar4 stM := tfsEpochLe_of_start hsr hsm
    (BeamcProofs.CertCheck.StartGrows.start_to_srcMust hsr hsm).1 hno3
  have hblM : BeamcProofs.CertCheck.Region.RegionBelow stM ar4.nodes.val.length :=
    BeamcProofs.CertCheck.StartGrows.regionBelow_srcMust hsr hsm
  have ht0 := tfsEpochLe_of_applySrcProjs hasp hno4s (by rw [hps0]; rfl) htM hblM
  have hup0 : BeamcProofs.CertCheck.MovedRec.UpTo st2s := by
    obtain ⟨-, h1, h2⟩ := BeamcProofs.CertCheck.TagsWalk.startRun_facts hsr
    have hmf := BeamcProofs.CertCheck.SrcMustFacts.srcMustStep_frame hsm
    unfold BeamcProofs.CertCheck.SrcMustFacts.OnlyFactsChanged at hmf
    obtain ⟨-, -, ⟨_, _, _, hst2s⟩, -⟩ := BeamcProofs.CertCheck.CutWalk.apply_src_projs_fields hasp
    exact ⟨by rw [hst2s, hmf, h1]; simp, by rw [hst2s, hmf, h2]; simp⟩
  have bmStart : BeamcProofs.CertCheck.SegStep.BelowM (ar4s, st2s) := by
    obtain ⟨-, -, ⟨_, _, _, hst2s⟩, -⟩ := BeamcProofs.CertCheck.CutWalk.apply_src_projs_fields hasp
    intro e he; rw [hst2s] at he
    have hmf := BeamcProofs.CertCheck.SrcMustFacts.srcMustStep_frame hsm
    unfold BeamcProofs.CertCheck.SrcMustFacts.OnlyFactsChanged at hmf
    rw [hmf] at he
    obtain ⟨-, h1, -⟩ := BeamcProofs.CertCheck.TagsWalk.startRun_facts hsr
    rw [h1] at he; cases he
  have hblStart : BeamcProofs.CertCheck.Region.RegionBelow st2s ar4s.nodes.val.length := by
    exact BeamcProofs.CertCheck.Walk.regionBelow_mono ⟨p4s, o4s⟩ hblM
  exact (tfsEpochLe_of_walkRun R gcG hw (.inl hy) ht0 hblStart hup0 bmStart
    (fun q hq => by rw [hps0] at hq; cases hq) hno).1

open scoped Classical in
set_option maxHeartbeats 3000000 in
/-- **`CPrem` at a call of an accepted path** for a barrier whose results have SSA type `ty`. When `ty ≠ .Term`,
`noFreshT` says the barrier's results are already named (no fresh term nodes are created). -/
theorem barPrem_walk_ty (gcG : GcGrows) {X : CutCtx World} {eC eC' : Nat → BitVec 64} {pin : EntryPin} {c : Nat}
    {ma : BeamcProofs.SsaSym.W.Openings} {cm : Nat → Nat → Option BeamcProofs.Sim.Memory} {σs : State World}
    {σt σt' : BeamcProofs.Sim.MachEv.State World} {pi ci : Usize} {ar0 : Arena} {w0 : U64} {tr : List (Nat × Nat)}
    (hA : Accepted X pi ci ar0 w0) (ct : PathTrace X pi ci tr) {i : Nat} (hlt : i + 1 < tr.length) {y : WState}
    {psT : certcheck_mach.path_check.P} {lits : certcheck_word.Lits} (ht : TgtAt X pi ci ar0 w0 i y psT lits)
    (hpc : pi.val < X.cert.cut.paths.val.length) (hsg : ci.val < X.segs.val.length)
    {ar ar2 : Arena} {st st2 : certcheck_mach.MState} {cur cur2 : certcheck_mach.Cursor}
    {ps' : certcheck_mach.path_check.P} {step op imm args}
    (hi : Iter X.segs.val[ci.val] (alloc.vec.Vec.deref X.cert.cut.paths.val[pi.val].g_arms) y
      (ar, st, cur, .Barrier step op imm args, false))
    (hte : certcheck_mach.path_check.tgt_event ar X.segs.val[ci.val] st psT cur (.Barrier step op imm args) =
      ok ((opt_verify.VALID, none), ar2, st2, ps', cur2)) (fa2 : Facts ar2) (uq2 : ValUniq ar2)
    (sia2 : InArena (ar2, st2)) {stp : opt_verify.seg.SymStep} {op' : U32} {imm' : alloc.vec.Vec U64}
    {args' : alloc.vec.Vec U32} {ro : alloc.vec.Vec opt_verify.seg.Loc}
    (hstp : X.segs.val[ci.val].steps.val[step.val]? = some stp) (hk : stp.kind = .Barrier op' imm' args' ro)
    (hcol' : certcheck_mach.barrier_collects op' = ok true)
    (noBsm : op' ≠ certcheck_mach.path_check.B_PRIM ∨ imm'.val[0]? ≠ some (UScalar.cast .U64 ssa.PRIM_BS_START_MATCH))
    {arC : Arena} (pre : arC.nodes.val <+: y.1.nodes.val)
    (chk : opt_verify.seg.check_segment arC X.segs.val[ci.val] = ok true) (s8 : Slots8 (alloc.vec.Vec.deref ro))
    (off : BeamcProofs.Sim.MachEv.OffInMem X.prog σt')
    (sees : (heapView X.arch X.prog σt').Sees X.prog.literals)
    (memOpen : ma.Opens st2.epoch.val σt'.m.mem (heapView X.arch X.prog σt')) {R R' : Reads} (memR : R'.mem = σt'.m.mem)
    {RR : Arena → U64 → Nat → Reads} {H : Nat → BeamcProofs.Sim.HeapView} (hRR : RR ar0 w0 (i + 1) = R')
    (hH : H (i + 1) = heapView X.arch X.prog σt') {Ret : Place → Prop}
    {ty : BeamcCore.Opt.ssa.ValType}
    (onlyR : OnlyPlaces (wArena ar) Ret stp.writes.val)
    (cxE : ∀ p, Ret p → p.word pin.ctx R' = wordAt X R' p)
    (retW : ∀ p, Ret p → ((∃ v, LaneRepr (heapView X.arch X.prog σt') .Term (wordAt X R' p) v) ∧
        ∀ bar, ps'.bars.val[psT.bars.val.length]? = some bar → ∀ r ∈ bar.results.val, ∀ u,
          ar.nodes.val[r.val]? = some (.Val u) → X.f.val_types.val[u.val]? = some .Term) ∨
      (wordAt X R' p = BeamcProofs.Sim.MachEv.theNonValue ∧ ResNamed ar psT ps' step ∧
        ¬ (op = certcheck_mach.path_check.B_PRIM ∧ imm.val[0]? = some 11#u64)) ∨
      (∃ b : Bool, wordAt X R' p = (if b then 1 else 0) ∧ ResNamed ar psT ps' step ∧
        ∀ bar, ps'.bars.val[psT.bars.val.length]? = some bar → ∀ r ∈ bar.results.val, ∀ u,
          ar.nodes.val[r.val]? = some (.Val u) → Has (wArena ar2) st2 p r.val →
            X.f.val_types.val[u.val]? = some .Bool) ∨
      (∃ (flag flagReg : U32),
        ((∃ kf, (wArena ar)[flag.val]? = some (.Fresh kf)) ∨ (∃ e ∈ psT.bar_res.val, e.1 = step)) ∧
        (∀ bar, ps'.bars.val[psT.bars.val.length]? = some bar →
          bar.op = certcheck_mach.path_check.B_PRIM ∧ bar.imm.val[0]? = some 11#u64 ∧
          bar.results.val[0]? = some flag) ∧
        (∀ q, Has (wArena ar2) st2 q flag.val → q = .reg flagReg.val) ∧
        wordAt X R' (.reg flagReg.val) = 0 ∧
        p ≠ .reg flagReg.val))
    (memNamed : ∀ off, Ret (.ctx off) → ResNamed ar psT ps' step)
    (resTy : ∀ bar, ps'.bars.val[psT.bars.val.length]? = some bar → ∀ r ∈ bar.results.val, ∀ u,
      ar.nodes.val[r.val]? = some (.Val u) →
        X.f.val_types.val[u.val]? = some .Term ∨ X.f.val_types.val[u.val]? = some .Bool)
    {Zn Zn' : Zones} {vn : Nat → Option (BeamcCore.Opt.ssa.ValType × FullVal)} {npin : Nat → Option (BitVec 64)}
    (noF : (∀ e ∈ psT.bar_res.val, e.1 = step → ∀ t ∈ e.2.val, ∀ j, ar.nodes.val[t.val]? ≠ some (.Fresh j)) ∨
      ∃ (flag flagReg : U32),
        MapGetFlag ar st psT step psT.lits npin flag ∧
        (∀ bar, ps'.bars.val[psT.bars.val.length]? = some bar →
          ∀ y ∈ bar.results.val, (∃ k, ar.nodes.val[y.val]? = some (.Val k)) ∨ y = flag) ∧
        (∀ p, Has (wArena ar2) st2 p flag.val → p = .reg flagReg.val) ∧
        (∀ bar, ps'.bars.val[psT.bars.val.length]? = some bar →
          bar.op = certcheck_mach.path_check.B_PRIM ∧ bar.imm.val[0]? = some 11#u64) ∧
        RegHolds st2 flagReg flag.val)
    (ba0 : Below (y.1, y.2.1)) (pf0 : PendFree psT psT.lits (y.1, y.2.1)) (al0 : AliveIn y.1 psT y.2.1.epoch)
    (vo : ValOf X c σs (heapView X.arch X.prog σt) pi ci ar0 w0 (pwOf X RR H ci pi ar0 w0) y psT vn npin)
    (coh : CohAtP (CutEnvV X eC pin ma Zn npin y psT) Zn R (heapView X.arch X.prog σt) cm ma vn npin psT.lits (ar, st))
    (M : BarMach X σt σt' R R' eC' (CutEnvV X eC pin ma Zn npin y psT) (alloc.vec.Vec.deref ro) stp ar st st2 Zn Zn') :
    ∃ fz mv, CPrem (Zn := Zn) (hv := heapView X.arch X.prog σt) (Pend ps') R R' Zn' (heapView X.arch X.prog σt') ma
      (excVn psT ps' npin vn) npin fz ps'.lits ar X.segs.val[ci.val] st psT cur step ar2 st2 cur2
      (CutEnvV X eC pin ma Zn npin y psT) (CutEnvV X eC' pin ma Zn' (barPin ps' npin fz st2 R' mv)
        (ar2, st2, cur2, certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true) ps') mv ∧
      BeamcProofs.CertCheck.CutWalk.AspFacts X ma Zn' σt' (excVn psT ps' npin vn)
        ar X.segs.val[ci.val] st psT cur step ar2 st2 cur2 := by
  have hr := BeamcProofs.RouteB.Checker.Walk.iter_running hi
  have g2 : Grow (ar, st) (ar2, st2) := tgt_event_grow (barGrows gcG) hte
  have fa : Facts ar := BeamcProofs.CertCheck.Walk.facts_back' (a := (ar, st)) (b := (ar2, st2)) g2 fa2
  have gy : Grow (y.1, y.2.1) (ar, st) := iter_grow hi (good_of_event hte)
  have fy : Facts y.1 := BeamcProofs.CertCheck.Walk.facts_back' (a := (y.1, y.2.1)) (b := (ar, st)) gy fa
  have preY : y.1.nodes.val <+: ar.nodes.val := gy.1
  have pre2 : ar.nodes.val <+: ar2.nodes.val := g2.1
  obtain ⟨nny, nn2⟩ := BeamcProofs.CertCheck.NoNewValue.event_noNew R hA ct hlt ht hpc hsg hi hte
  have nnY2 : NoNewVal (wArena y.1) (wArena ar2) :=
    BeamcProofs.CertCheck.NoNewValue.NoNewVal.trans nny nn2 (wArena_prefix pre2)
  have hcol : certcheck_mach.barrier_collects op = ok true := by
    rw [← BeamcProofs.CertCheck.CutEndLabel.barrierEv_op hi hstp hk]
    exact hcol'
  have colS : ∀ stp1, X.segs.val[ci.val].steps.val[step.val]? = some stp1 → ∀ op1 imm1 args1 roots1,
      stp1.kind = .Barrier op1 imm1 args1 roots1 → certcheck_mach.barrier_collects op1 = ok true := by
    intro stp1 h1 op1 imm1 args1 roots1 k1
    rw [← Option.some.inj (hstp.symm.trans h1), hk] at k1
    cases k1
    exact hcol'
  -- the state the walk stops in
  have ss := BeamcProofs.CertCheck.CallMove.stop_sstep R hi
  have hterms : st.terms = y.2.1.terms := ss.1.2.2.2.2.2.2.2.1
  have hep : y.2.1.epoch = st.epoch := ss.1.2.2.2.2.1.symm
  have ba : Below (ar, st) := coh.1
  have pf := BeamcProofs.CertCheck.CallMove.pendFree_stop R hi ba0 pf0
  obtain ⟨arH, homY⟩ := BeamcProofs.CertCheck.StartGrows.homesInv_tgtAt' R gcG ht (.inl hr)
  have hom : HomesInv arH (ar, st) := BeamcProofs.CertCheck.HomesSp.homesInv_step ss.1 homY
  obtain ⟨rv0, dj⟩ := BeamcProofs.CertCheck.PendBarrier.res_at gcG R ht hr fy.2.2.1
  have rv : ResVal psT ar := fun e he v hv =>
    (rv0 e he v hv).imp (fun ⟨k, hk⟩ => ⟨k, prefix_getElem? preY hk⟩) (fun ⟨j, hj⟩ => ⟨j, prefix_getElem? preY hj⟩)
  have pf2 := BeamcProofs.CertCheck.PendBarrier.pendFree_barrier R hte ba hom rv dj sia2 pf
    (by rw [(BeamcProofs.CertCheck.TagsWalk.step_facts ss.1).2.1, ss.1.2.2.2.2.1]
        exact (BeamcProofs.CertCheck.MovedRec.tgtAt_upTo R ht hr).1)
  obtain ⟨hrb, hbs⟩ := BeamcProofs.CertCheck.EventBarrier.tgtEvent_barrier_ps hte
  have down : ∀ x, ¬ Pend psT x → ¬ Pend ps' x := fun x hn hp => hn (hp.of_push hrb hbs)
  have hsub := BeamcProofs.CertCheck.WalkRecord.barrier_lits_sub R hte
  -- the values
  obtain ⟨arS, Es, preS, -, envT, link⟩ := BranchFactsOf.vals_linked R gcG hA ht hr vo.1
  have lane : BeamcProofs.CertCheck.VnLane.VnLane vn := vo.2.2.2.1
  have nf : NodeFacts ar st vn :=
    vo.2.2.2.2.keep (.of_eq (BeamcProofs.CertCheck.TagsWalk.step_facts ss.1).1) preY
  obtain ⟨EsP, pv0⟩ := pendVal_of_src R gcG hA ht hr vo.1 rv0
  have pv : PendVal (pwOf X RR H ci pi ar0 w0) ar psT vn EsP := pv0.of_push preY rfl (fun _ h => h)
  have hub : certcheck_mach.path_check.unboxed_lanes X.f = ok y.2.1.unboxed := by
    unfold TgtAt at ht
    obtain ⟨_, _, _, w1, ar3, st0, stM, env, rd, ar4, br, bf, tr, sp, ar4s, st2s, ps0, al, hsr, _, _, _, hsm, _, _, hasp, hw⟩ := ht
    obtain ⟨-, -, ⟨_, _, _, hst2s⟩, -⟩ := apply_src_projs_fields hasp
    have hmf := BeamcProofs.CertCheck.SrcMustFacts.srcMustStep_frame hsm
    rw [BeamcProofs.CertCheck.RegsIn.unboxed_run R hw (.inl hr), hst2s]
    dsimp only
    rw [show stM.unboxed = st0.unboxed by unfold BeamcProofs.CertCheck.SrcMustFacts.OnlyFactsChanged at hmf; rw [hmf]]
    exact BeamcProofs.CertCheck.StartUnboxed.startRun_unboxed hsr
  -- the event's parts
  obtain ⟨vals, ar1, res, terms, arB, stB, psMid, psAsp, bp, -, hasp, hbars⟩ := barrier_bar hte
  obtain ⟨hpreB2, hovB2, ⟨_, _, _, hst2A⟩, -⟩ := BeamcProofs.CertCheck.CutWalk.apply_src_projs_fields hasp
  have valsVal : ∀ t ∈ vals.val, (∃ k, ar.nodes.val[t.val]? = some (.Val k)) ∨
      ∃ k, ar.nodes.val[t.val]? = some (.Fresh k) := by
    intro t ht
    rcases BeamcProofs.CertCheck.ResVal.valsVal_of bp.1 rv t ht with hV | ⟨j, hj⟩
    · exact .inl hV
    · exact .inr ⟨j, hj⟩
  let arB0 : Arena := arB
  let stB0 : certcheck_mach.MState := stB
  have gAsp : Grows arB ar2 := ⟨hpreB2, hovB2⟩
  have faB0 : Facts arB0 := BeamcProofs.CertCheck.Walk.facts_back' (a := (arB, stB)) (b := (ar2, st2)) gAsp fa2
  have stAsp : stB0 = stB := rfl
  have hst2_fields : st2.regs = stB.regs ∧ st2.mem = stB.mem ∧ st2.unboxed = stB.unboxed ∧
      st2.epoch = stB.epoch ∧ st2.ctx_slots = stB.ctx_slots := by
    rw [hst2A]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  have hbar : ps'.bars.val[psT.bars.val.length]? =
      some { step, op, imm, args, results := res, epoch := st.epoch } := by
    rw [hbars, List.getElem?_append_right le_rfl]; simp
  let fz0 : Nat → Option (BitVec 64) := fzOf ar ar1 ar2 st2 pin.ctx R'
  let fz : Nat → Option (BitVec 64) :=
    if hmg : ∃ (flag flagReg : U32),
        MapGetFlag ar st psT step psT.lits npin flag ∧
        (∀ bar, ps'.bars.val[psT.bars.val.length]? = some bar →
          ∀ y ∈ bar.results.val, (∃ k, ar.nodes.val[y.val]? = some (.Val k)) ∨ y = flag) ∧
        (∀ p, Has (wArena ar2) st2 p flag.val → p = .reg flagReg.val) ∧
        (∀ bar, ps'.bars.val[psT.bars.val.length]? = some bar →
          bar.op = certcheck_mach.path_check.B_PRIM ∧ bar.imm.val[0]? = some 11#u64) ∧
        RegHolds st2 flagReg flag.val then
      fun x => if x = hmg.choose.val then some (R'.reg hmg.choose_spec.choose.val) else fz0 x
    else fz0
  have hfz_none_of_state : ∀ i, i < ar.nodes.val.length → BeamcProofs.CertCheck.Live.StateNode st i →
      fz i = none := by
    intro i hi hsn
    have hfz0_none : fz0 i = none := by
      cases h0 : fz0 i with
      | none => rfl
      | some w0 =>
        have hge := (fzNew_of ar ar1 ar2 st2 pin.ctx R' i w0 h0).1
        omega
    by_cases hmg : ∃ (flag flagReg : U32),
        MapGetFlag ar st psT step psT.lits npin flag ∧
        (∀ bar, ps'.bars.val[psT.bars.val.length]? = some bar →
          ∀ y ∈ bar.results.val, (∃ k, ar.nodes.val[y.val]? = some (.Val k)) ∨ y = flag) ∧
        (∀ p, Has (wArena ar2) st2 p flag.val → p = .reg flagReg.val) ∧
        (∀ bar, ps'.bars.val[psT.bars.val.length]? = some bar →
          bar.op = certcheck_mach.path_check.B_PRIM ∧ bar.imm.val[0]? = some 11#u64) ∧
        RegHolds st2 flagReg flag.val
    · simp only [fz, dite_eq_left hmg]
      have hne : i ≠ hmg.choose.val := fun heq => hmg.choose_spec.choose_spec.1.2.2.1 (heq ▸ hsn)
      rw [ite_eq_right hne, hfz0_none]
    · simp only [fz, dite_eq_right hmg, hfz0_none]
  have nfE : NodeFacts ar st (excVn psT ps' npin vn) :=
    ⟨nf.tagsIn, nf.sizesIn, nf.sizesPos, fun t v h1 h2 => nf.val t v h1 (excVn_term h2)⟩
  have l1 := bp.2.1
  have faB : Facts arB := BeamcProofs.CertCheck.Walk.facts_back' (a := (arB, stB)) (b := (ar2, st2)) ⟨hpreB2, hovB2⟩ fa2
  obtain ⟨g1, fa1, nn1, termsRes, hfz, resNodes⟩ := EventBarrier.barParts_grow gcG.2 bp faB valsVal
    fz0 (fzNew_of _ _ _ _ _ _)
  have noFresh : ResNamed ar psT ps' step → ∀ t ∈ (alloc.vec.Vec.deref terms).val,
      ¬ ∃ k, ar1.nodes.val[t.val]? = some (.Fresh k) := by
    rcases noF with noF0 | ⟨flag, flagReg, mgf, resSub, onlyFlag, noFreshT⟩
    · intro h
      have valsVal' : ∀ t ∈ vals.val, ∃ k, ar.nodes.val[t.val]? = some (.Val k) := by
        intro t ht
        rcases valsVal t ht with hV | ⟨j, hj⟩
        · exact hV
        · rcases bp.1 with h0 | ⟨e, he, hes, rfl⟩
          · rw [h0] at ht; cases ht
          · exact absurd hj (noF0 e he hes t ht j)
      exact terms_named bp valsVal' (h.imp_left fun hb => hb _ hbar)
    · intro _ t ht
      exact terms_noFresh_mapGet bp mgf.1 mgf.2.1 (resSub _ hbar) valsVal fa1 t ht
  have pre1 : ar.nodes.val <+: ar1.nodes.val := g1.1
  have g01 : Grows ar ar1 := ⟨g1.1, g1.2⟩
  have dm : ∀ {t : U32}, t ∈ (alloc.vec.Vec.deref res).val → t ∈ res.val := fun h => by
    rwa [BeamcProofs.Ssa.deref_val] at h
  have md : ∀ {t : U32}, t ∈ res.val → t ∈ (alloc.vec.Vec.deref res).val := fun h => by
    rwa [BeamcProofs.Ssa.deref_val]
  have mt : ∀ {t : U32}, t ∈ terms.val → t ∈ (alloc.vec.Vec.deref terms).val := fun h => by
    rwa [BeamcProofs.Ssa.deref_val]
  obtain ⟨_, _, nres, _, -, -, -, -, -, hl, -⟩ := bp.2.2.2.2
  obtain ⟨once, nodup⟩ : (∀ b ∈ psT.bars.val, b.step ≠ step) ∧ vals.val.Nodup := by
    unfold TgtAt at ht
    obtain ⟨_, _, _, w1, ar3, st0, stM, env, rd, ar4, br, bf, trs, sp, ar4s, st2s, ps0, al, -, -, hpr, -, hsm, -, _, hasp, hw⟩ := ht
    obtain ⟨p4s, o4s, -, ⟨ws0, hps0⟩⟩ := apply_src_projs_fields hasp
    obtain ⟨_, _, crun⟩ := ct
    have c0 : CurRun X.segs.val[ci.val] (alloc.vec.Vec.deref X.cert.cut.paths.val[pi.val].g_arms)
        { step := 0#u32, choice := 0#u32 } tr := by
      unfold CurRun
      simpa [BeamcProofs.Ssa.deref_val] using crun
    have no4 : ar4.overflow = false := BeamcProofs.CertCheck.LiveWalk.ovf_of_grows
      (BeamcProofs.CertCheck.LiveWalk.grows_trans ⟨p4s, o4s⟩
        (walkRun_grow R gcG (barGrows gcG) hw (.inl hr))) fy.2.2.1
    exact ⟨BeamcProofs.CertCheck.BarStepOnce.barStep_once
        (BeamcProofs.CertCheck.BarStepOnce.segFwd_of_check_segment chk) (WalkRun.iter hw hi) rfl c0 (by rw [hps0]; rfl),
      by
        rcases bp.1 with h0 | ⟨e, he, -, rfl⟩
        · rw [h0]; exact List.nodup_nil
        · rw [BeamcProofs.CertCheck.ResVal.walkRun_barRes hw, hps0] at he
          exact BeamcProofs.CertCheck.PairedVal.paired_results_nodup hpr no4 e he⟩
  have ba1 : Below (ar1, st) :=
    ⟨ba.1, fun r x h => lt_of_lt_of_le (ba.2.1 r x h) pre1.length_le,
      ba.2.2.imp id fun hf => lt_of_lt_of_le hf pre1.length_le⟩
  have hom1 : HomesInv arH (ar1, st) := ⟨hom.1, BeamcProofs.CertCheck.LiveWalk.grows_trans hom.2 g01⟩
  have hP : BeamcProofs.CertCheck.Walk.FrameStable (CutEnvV X eC pin ma Zn npin y psT) :=
    BeamcProofs.CertCheck.Walk.frameStable_walkEnvS _ _ _ _ _ _ _ _ _
  have c1 : CohAtP (CutEnvV X eC pin ma Zn npin y psT) Zn R (heapView X.arch X.prog σt) cm ma vn
      (fun x => (fz x).or (npin x)) psT.lits (ar1, st) := by
    by_cases hmg : ∃ (flag flagReg : U32),
        MapGetFlag ar st psT step psT.lits npin flag ∧
        (∀ bar, ps'.bars.val[psT.bars.val.length]? = some bar →
          ∀ y ∈ bar.results.val, (∃ k, ar.nodes.val[y.val]? = some (.Val k)) ∨ y = flag) ∧
        (∀ p, Has (wArena ar2) st2 p flag.val → p = .reg flagReg.val) ∧
        (∀ bar, ps'.bars.val[psT.bars.val.length]? = some bar →
          bar.op = certcheck_mach.path_check.B_PRIM ∧ bar.imm.val[0]? = some 11#u64) ∧
        RegHolds st2 flagReg flag.val
    · let flag := hmg.choose
      let flagReg := hmg.choose_spec.choose
      obtain ⟨mgf, -, -, -, -⟩ := hmg.choose_spec.choose_spec
      obtain ⟨kf, hkf⟩ := mgf.1
      have hltf : flag.val < ar.nodes.val.length := by
        have h := (List.getElem?_eq_some_iff.mp hkf).1
        simpa [wArena, List.length_map, flag] using h
      have hsub_y : ∀ b ∈ y.2.1.ctx_slots.val, b ∈ y.2.1.terms.val :=
        BeamcProofs.CertCheck.CtxSlotsSub.ctxSub_tgtAt R gcG ht (.inl hr) fy
      have hsub_st : ∀ b ∈ st.ctx_slots.val, b ∈ st.terms.val := by
        have rs := ss.1.2.2.2.2.2
        have ec : st.ctx_slots = y.2.1.ctx_slots := rs.2.2.2.2.2.2.2.2.2.2.2.2.2.2
        have et : st.terms = y.2.1.terms := rs.2.2.1
        rw [ec, et]; exact hsub_y
      have hncs_flag : ∀ b ∈ st.ctx_slots.val, b.val ≠ flag.val :=
        fun b hb he => mgf.2.2.1 (.inr (.inr (.inr (.inr ⟨b, hsub_st b hb, he⟩))))
      have c0 := BeamcProofs.CertCheck.FinishBarrierWalk.cohAtP_repin_fresh
        (w := R'.reg flagReg.val) hP R coh hkf fa.2.1 mgf.2.2.1 mgf.2.2.2.1
        mgf.2.2.2.2.1 mgf.2.2.2.2.2.1 mgf.2.2.2.2.2.2 hncs_flag
      have cg := BeamcProofs.CertCheck.FinishBarrierWalk.cohAtP_grow_pin hP R c0 g1 fa1 nn1 fz0 hfz
      have heq : (fun x => (Function.update npin flag.val (some (R'.reg flagReg.val)) x).or (fz0 x)) =
          (fun x => (fz x).or (npin x)) := by
        funext x
        have efz : fz = fun y => if y = flag.val then some (R'.reg flagReg.val) else fz0 y := by
          dsimp only [fz]
          rw [dite_eq_left hmg]
        rw [efz]
        by_cases hx : x = flag.val
        · rw [hx]
          have hf0 : fz0 flag.val = none := by
            cases h0 : fz0 flag.val with
            | none => rfl
            | some w0 =>
              have hge := (fzNew_of ar ar1 ar2 st2 pin.ctx R' _ _ h0).1
              exact absurd hltf (Nat.not_lt.mpr hge)
          simp [Function.update_self, hf0]
        · simp only [Function.update_of_ne hx, ite_eq_right hx]
          cases h0 : fz0 x with
          | none => simp
          | some w0 =>
            have hge := (fzNew_of ar ar1 ar2 st2 pin.ctx R' _ _ h0).1
            cases hp0 : npin x with
            | none => simp
            | some wp =>
              obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, pn0, -⟩ := coh
              have hltp := (pn0 x wp hp0).1
              exact absurd hltp (Nat.not_lt.mpr hge)
      rwa [heq] at cg
    · have efz : fz = fz0 := by
        dsimp only [fz]
        rw [dite_eq_right hmg]
      rw [efz]
      have heq : (fun x => (npin x).or (fz0 x)) = (fun x => (fz0 x).or (npin x)) := by
        funext x
        cases h0 : fz0 x with
        | none => simp
        | some w0 =>
          have hge := (fzNew_of ar ar1 ar2 st2 pin.ctx R' _ _ h0).1
          cases hp0 : npin x with
          | none => simp
          | some wp =>
            obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, pn0, -⟩ := coh
            have hltp := (pn0 x wp hp0).1
            exact absurd hltp (Nat.not_lt.mpr hge)
      have cg := BeamcProofs.CertCheck.FinishBarrierWalk.cohAtP_grow_pin hP R coh g1 fa1 nn1 fz0 hfz
      rwa [heq] at cg
  have pfd : PendFree psT ps'.lits (ar, st) := ⟨pf.1, fun p hp => pf.2.1 p (hsub p hp), by
    intro q hq
    exact pf.2.2 q hq⟩
  obtain ⟨st1', hfin', cs', hcs'⟩ := bp.2.2.2.1
  have resHeld := BeamcProofs.CertCheck.BarrierSorted.results_has'' R hfin' c1 resNodes
  have tnew : ∀ t ∈ (alloc.vec.Vec.deref terms).val, (∃ k, ar1.nodes.val[t.val]? = some (.Fresh k)) →
      ar.nodes.val.length ≤ t.val := by
    rintro t htm ⟨k, hf⟩
    rcases l1.2.2.2 t (dm (bp.2.2.1 t htm)) with h | h
    · rcases valsVal t h with ⟨u, hu⟩ | ⟨u, hu⟩
      · have e := (prefix_getElem? pre1 hu).symm.trans hf; simp at e
      · rcases noF with noF0 | ⟨_, _, mgf, resSub, _, noFreshT⟩
        · rcases bp.1 with h0 | ⟨e, he, hes, rfl⟩
          · rw [h0] at h; cases h
          · exact absurd hu (noF0 e he hes t h u)
        · exact absurd ⟨k, hf⟩ (terms_noFresh_mapGet bp mgf.1 mgf.2.1 (resSub _ hbar) valsVal fa1 t htm)
    · exact (h fa1.2.2.1).1
  have fzOk : ∀ x w, fz x = some w →
      (ar.nodes.val.length ≤ x ∧ x < ar1.nodes.val.length) ∨
      (∃ k, (wArena ar)[x]? = some (.Fresh k) ∧ ¬ BeamcProofs.CertCheck.Live.StateNode st x ∧
        (npin x = none ∨ ∃ r, RegHolds st2 r x) ∧
        (∀ (i : Nat) (nd : WNode), (wArena ar)[i]? = some nd →
          ∀ ch ∈ BeamcProofs.CertCheck.EvalStable.kidsW nd, ch.val ≠ x) ∧
        (∀ p ∈ ps'.lits.v.val, p.1.val ≠ x) ∧
        (∀ b o sz, 0 < sz.val → BeamcProofs.CertCheck.Region.HeapWord b o sz st → b.val ≠ x) ∧
        (∀ b o sz, 0 < sz.val → BeamcProofs.CertCheck.Region.TermWord b o sz st → b.val ≠ x) ∧
        (∀ b ∈ st.ctx_slots.val, b.val ≠ x) ∧
        ∀ y w', fz y = some w' → y < ar.nodes.val.length → y = x) := by
    intro x w hx
    by_cases hmg : ∃ (flag flagReg : U32),
        MapGetFlag ar st psT step psT.lits npin flag ∧
        (∀ bar, ps'.bars.val[psT.bars.val.length]? = some bar →
          ∀ y ∈ bar.results.val, (∃ k, ar.nodes.val[y.val]? = some (.Val k)) ∨ y = flag) ∧
        (∀ p, Has (wArena ar2) st2 p flag.val → p = .reg flagReg.val) ∧
        (∀ bar, ps'.bars.val[psT.bars.val.length]? = some bar →
          bar.op = certcheck_mach.path_check.B_PRIM ∧ bar.imm.val[0]? = some 11#u64) ∧
        RegHolds st2 flagReg flag.val
    · let flag := hmg.choose
      obtain ⟨mgf, -, -, -, hfr⟩ := hmg.choose_spec.choose_spec
      have efz : fz = fun y => if y = flag.val then some (R'.reg hmg.choose_spec.choose.val) else fz0 y := by
        dsimp only [fz]; rw [dite_eq_left hmg]
      rw [efz] at hx
      by_cases hxf : x = flag.val
      · subst hxf
        obtain ⟨kf, hkf⟩ := mgf.1
        have hsub_y : ∀ b ∈ y.2.1.ctx_slots.val, b ∈ y.2.1.terms.val :=
          BeamcProofs.CertCheck.CtxSlotsSub.ctxSub_tgtAt R gcG ht (.inl hr) fy
        have hsub_st : ∀ b ∈ st.ctx_slots.val, b ∈ st.terms.val := by
          have rs := ss.1.2.2.2.2.2
          have ec : st.ctx_slots = y.2.1.ctx_slots := rs.2.2.2.2.2.2.2.2.2.2.2.2.2.2
          have et : st.terms = y.2.1.terms := rs.2.2.1
          rw [ec, et]; exact hsub_y
        refine .inr ⟨kf, hkf, mgf.2.2.1, .inr ⟨_, hfr⟩, mgf.2.2.2.1, fun p hp => mgf.2.2.2.2.1 p (hsub p hp),
          mgf.2.2.2.2.2.1, mgf.2.2.2.2.2.2,
          fun b hb he => mgf.2.2.1 (.inr (.inr (.inr (.inr ⟨b, hsub_st b hb, he⟩)))),
          fun y w' hy hylt => ?_⟩
        by_contra hne
        rw [efz] at hy
        dsimp only at hy
        rw [ite_eq_right hne] at hy
        have := (fzNew_of _ _ _ _ _ _ y w' hy).1
        omega
      · dsimp only at hx
        rw [ite_eq_right hxf] at hx
        exact .inl (fzNew_of _ _ _ _ _ _ x w hx)
    · have efz : fz = fz0 := by dsimp only [fz]; rw [dite_eq_right hmg]
      rw [efz] at hx
      exact .inl (fzNew_of _ _ _ _ _ _ x w hx)
  have onlyR2 : ∀ {stp'}, X.segs.val[ci.val].steps.val[step.val]? = some stp' →
      OnlyPlaces (wArena ar) Ret stp'.writes.val :=
    fun h => by rw [← Option.some.inj (hstp.symm.trans h)]; exact onlyR
  let mv : Nat → Option (BitVec 64) := fun y =>
    if h : (∃ k, arB0.nodes.val[y]? = some (.Fresh k)) ∧
        (∃ ep' w0 b, b.val = y ∧ ep'.val = st.epoch.val + 1 ∧ (ep', w0, b) ∈ stB0.moved.val) ∧
        ∃ e ∈ stB0.mem.val, e.2.1 = 8#u8 ∧ e.2.2.val = y ∧
          BeamcProofs.CertCheck.HomesSp.SpTerm (wArena arB0) e.1.val
    then some (R'.mem.read64 (BeamcProofs.CertCheck.CutWalk.evalSp pin.sp (wArena arB0) (Classical.choose h.2.2).1.val))
    else if h : ∃ r : U32,
        certcheck_mach.loc_in (alloc.vec.Vec.deref ro) (.Reg r) = ok true ∧
        (∃ k, arB0.nodes.val[y]? = some (.Fresh k)) ∧
        (¬ ∃ e ∈ stB0.regs.val, e.2.val = y) ∧
        (∃ ep' w0 b, b.val = y ∧ ep'.val = st.epoch.val + 1 ∧ (ep', w0, b) ∈ stB0.moved.val ∧
          (w0 ∈ st.terms.val ∨
            (certcheck_mach.is_known_term ar1 st w0 = ok true ∧
              ((∃ a ep, ar1.nodes.val[w0.val]? = some (.Load a ep)) ∨
                ∃ k, ar1.nodes.val[w0.val]? = some (.Fresh k)))) ∧
          RegHolds st r.val w0.val)
    then some (R'.reg (Classical.choose h).val)
    else none
  refine ⟨fz, mv, cPrem_of_parts (mv := mv) bp hasp ⟨valsVal,
    fun x w hx => by
      by_cases hmg : ∃ (flag flagReg : U32),
          MapGetFlag ar st psT step psT.lits npin flag ∧
          (∀ bar, ps'.bars.val[psT.bars.val.length]? = some bar →
            ∀ y ∈ bar.results.val, (∃ k, ar.nodes.val[y.val]? = some (.Val k)) ∨ y = flag) ∧
          (∀ p, Has (wArena ar2) st2 p flag.val → p = .reg flagReg.val) ∧
          (∀ bar, ps'.bars.val[psT.bars.val.length]? = some bar →
            bar.op = certcheck_mach.path_check.B_PRIM ∧ bar.imm.val[0]? = some 11#u64) ∧
          RegHolds st2 flagReg flag.val
      · simp only [fz, dite_eq_left hmg] at hx
        by_cases hxf : x = hmg.choose.val
        · subst hxf
          obtain ⟨mgf, -, -, -, hregF⟩ := hmg.choose_spec.choose_spec
          obtain ⟨kf, hkf⟩ := mgf.1
          have hsub_y : ∀ b ∈ y.2.1.ctx_slots.val, b ∈ y.2.1.terms.val :=
            BeamcProofs.CertCheck.CtxSlotsSub.ctxSub_tgtAt R gcG ht (.inl hr) fy
          have hsub_st : ∀ b ∈ st.ctx_slots.val, b ∈ st.terms.val := by
            have rs := ss.1.2.2.2.2.2
            have ec : st.ctx_slots = y.2.1.ctx_slots := rs.2.2.2.2.2.2.2.2.2.2.2.2.2.2
            have et : st.terms = y.2.1.terms := rs.2.2.1
            rw [ec, et]; exact hsub_y
          refine .inr ⟨kf, hkf, mgf.2.2.1, .inr ⟨hmg.choose_spec.choose, hregF⟩,
            mgf.2.2.2.1, (fun p hp => mgf.2.2.2.2.1 p (hsub p hp)), mgf.2.2.2.2.2.1, mgf.2.2.2.2.2.2,
            fun b hb he => mgf.2.2.1 (.inr (.inr (.inr (.inr ⟨b, hsub_st b hb, he⟩)))), ?_⟩
          intro y w' hy hylt
          simp only [fz, dite_eq_left hmg] at hy
          by_cases hyf : y = hmg.choose.val
          · exact hyf
          · rw [ite_eq_right hyf] at hy
            have hge := (fzNew_of ar ar1 ar2 st2 pin.ctx R' y w' hy).1
            omega
        · rw [ite_eq_right hxf] at hx
          exact .inl (fzNew_of _ _ _ _ _ _ x w hx)
      · simp only [fz, dite_eq_right hmg] at hx
        exact .inl (fzNew_of _ _ _ _ _ _ x w hx),
    colS, fun st1 hfin hc => ⟨?_, ?_, ?_, ?_⟩⟩, ?_⟩
  · -- the collection
    intro stp' ws cc arA stA stN v st3 run op1 imm1 args1 roots1 sv hk1 hsv hgb
    obtain ⟨cs, hcs⟩ := hc
    have hcs0 : stB0 = { st1 with ctx_slots := cs } := hcs
    have hcs_regs : st2.regs = st1.regs := by rw [hst2_fields.1, hcs]
    have hcs_mem : st2.mem = st1.mem := by rw [hst2_fields.2.1, hcs]
    have hcs_ub : st2.unboxed = st1.unboxed := by rw [hst2_fields.2.2.1, hcs]
    have hcs_ep : st2.epoch = st1.epoch := by rw [hst2_fields.2.2.2.1, hcs]
    have hcs_cs : st2.ctx_slots = cs := by rw [hst2_fields.2.2.2.2, hcs]
    have es : stp' = stp := Option.some.inj (run.1.symm.trans hstp)
    have er : roots1 = ro := by
      rw [es, hk] at hk1
      simp only [opt_verify.seg.StepKind.Barrier.injEq] at hk1
      exact hk1.2.2.2.symm
    rw [er]
    refine ⟨s8, BeamcProofs.CertCheck.HomesSp.homesStable_of_inv hom1 fa1.2.2.1,
      (fun y w h => by
        dsimp only [mv] at h
        split at h
        · rename_i hexS; exact hexS.1
        · split at h
          · rename_i hex; exact (Classical.choose_spec hex).2.1
          · cases h),
      fun arB stB out => ?_⟩
    obtain ⟨stepB, gBA, gA2, eub, emem, -, -, -, base⟩ := barrier_base run out ⟨op', imm', args', ro, es ▸ hk, hcol'⟩
    have gB : Grows ar1 arB := stepB.1
    have gB2 : Grows arB ar2 := BeamcProofs.CertCheck.LiveWalk.grows_trans gBA (BeamcProofs.CertCheck.LiveWalk.grows_trans gA2 gAsp)
    have faA : Facts arA := BeamcProofs.CertCheck.Walk.facts_back' (a := (arA, stA)) (b := (ar2, st2))
      (BeamcProofs.CertCheck.LiveWalk.grows_trans gA2 gAsp) fa2
    have faB : Facts arB := BeamcProofs.CertCheck.Walk.facts_back' (a := (arB, stB)) (b := (ar2, st2))
      ⟨gB2.1, gB2.2⟩ fa2
    have homB : HomesInv arH (arB, stB) := BeamcProofs.CertCheck.HomesSp.homesInv_step stepB hom1
    have preB : ar.nodes.val <+: arB.nodes.val := pre1.trans gB.1
    have slotTree : ∀ ad w, opt_verify.seg.Loc.Mem ad w ∈ (alloc.vec.Vec.deref ro).val →
        MachTree (wArena arB) ad.val ∧ isFlagsLeaf ((wArena arB)[ad.val]?) = false := fun ad w hm =>
      (BeamcProofs.CertCheck.GcTgtWalk.barRoots_tree faB.1 (pre.trans (preY.trans preB)) chk hstp hk ad w hm).2
    have resV := BeamcProofs.CertCheck.BarResNew.resNew_val pfd (fun _ => ba) bp.1 l1 once base gB faB
    have lk : LitsKept (wArena arB) st2.epoch.val (ubS stB) ps'.lits := by
      have hubEq : ubS stB = ubS st2 := by
        unfold ubS
        rw [hcs_ub, eub]
      rw [hubEq]
      have hS2 := bar_lits_kept hte hcol
      have hl : ∀ p ∈ ps'.lits.v.val, p.1.val < (wArena arB).length := fun p hp => by
        have hlt0 := coh.2.2.2.1 p (hsub p hp)
        have hle := preB.length_le
        simpa [wArena] using lt_of_lt_of_le hlt0 hle
      exact (hS2.down (by simpa [wArena] using gB2.1.map _) fa2.1 hl).sound
    have cvB : Cov (fun i => ¬ Pend psT i) arB stB := (base _ (fun _ => ba1) (pf.1.mono g01)).2
    have sameT : ∀ x : U32, BeamcProofs.CertCheck.ApplyGc.TermVal arA stB.terms.val x →
        excVn psT ps' npin vn x.val = vn x.val := by
      rintro x ⟨n, hn, h⟩
      refine excVn_keep fun hp => ?_
      obtain ⟨e, he, -, u, hu, hux⟩ := id hp
      rcases rv e he u hu with ⟨k, hk⟩ | ⟨j, hj⟩
      · rw [hux] at hk
        have hkB := prefix_getElem? preB hk
        obtain rfl : n = .Val k := Option.some.inj (hn.symm.trans (prefix_getElem? gBA.1 hkB))
        exact BeamcProofs.CertCheck.PendFree.reachL_here
          (cvB x.val (.inl (.inr (.inr (.inr (.inr ⟨x, h, rfl⟩)))))) faB.2.2.1 faB.2.2.2.1 faB.1 x.val .refl
          (BeamcProofs.CertCheck.PendFree.val_isValue hkB) hp
      · rw [hux] at hj
        have hjB := prefix_getElem? preB hj
        have hja := prefix_getElem? gBA.1 hjB
        rw [hn] at hja
        exact absurd hja (by cases n <;> simp at h ⊢)
    have laneA : ∀ E, CutEnvV X eC pin ma Zn npin y psT E → E.valNode = excVn psT ps' npin vn →
        TermLane arA (alloc.vec.Vec.deref ro) stA.regs.val cc.val (excVn psT ps' npin vn) := fun E hE _ =>
      BeamcProofs.CertCheck.BarTermRoots.termLane_barrier gcG hA ht hr vo hE.2.known.1 hterms (preY.trans pre1) out
        (nnY2.left (wArena_prefix (gA2.1.trans gAsp.1))) faA.2.2.1 sameT
    have eubY : stB.unboxed = y.2.1.unboxed :=
      (BeamcProofs.CertCheck.ApplyGcMem.Step.unboxed stepB).trans
        (BeamcProofs.CertCheck.ApplyGcMem.Step.unboxed ss.1)
    have unb : ∀ j w, (wArena arB)[j]? = some w → unbVal (ubS stB) w = true → ∀ x, vn j ≠ some (.Term, x) := by
      intro j w hw hu x
      have hlj : j < (wArena y.1).length := by
        by_contra hge
        have h0 := (nnY2.left (wArena_prefix gB2.1)) j w (Nat.le_of_not_lt hge) hw
        rw [BeamcProofs.CertCheck.GcTgtWalk.unbVal_value hu] at h0
        cases h0
      have hw0 : (wArena y.1)[j]? = some w := by
        rw [← BeamcProofs.CertCheck.Extend.old_at (wArena_prefix (preY.trans preB)) hlj]
        exact hw
      refine BeamcProofs.CertCheck.UnboxedLane.unbLane_vn hub link lane envT preS hw0 ?_ x
      rw [← eubY]
      exact hu
    have unbE : ∀ j w, (wArena arB)[j]? = some w → unbVal (ubS stB) w = true →
        ∀ x, excVn psT ps' npin vn j ≠ some (.Term, x) := fun j w hw hu x hx => unb j w hw hu x (excVn_term hx)
    have nd : ∀ m1 m2 (h1 : m1 < (alloc.vec.Vec.deref res).val.length)
        (h2 : m2 < (alloc.vec.Vec.deref res).val.length),
        (alloc.vec.Vec.deref res).val[m1] = (alloc.vec.Vec.deref res).val[m2] →
        ((wArena arB)[(alloc.vec.Vec.deref res).val[m1].val]?.any isValueNode) = true → m1 = m2 := by
      have key : ∀ l : List U32, l = res.val → ∀ m1 m2 (h1 : m1 < l.length) (h2 : m2 < l.length), l[m1] = l[m2] →
          ((wArena arB)[l[m1].val]?.any isValueNode) = true → m1 = m2 := by
        rintro _ rfl
        exact BeamcProofs.CertCheck.BarResNew.res_distinct hl gB faB.2.2.1 nodup
      exact key _ (BeamcProofs.Ssa.deref_val res)
    have onlyB : OnlyPlaces (wArena arB) Ret stp'.writes.val := (onlyR2 run.1).mono (wArena_prefix preB)
    have ctxE : ∀ E, CutEnvV X eC pin ma Zn npin y psT E → E.ctx = pin.ctx := fun E hE => hE.1.1.2.2
    -- a place that holds a pending result is one the call returns in
    have retOf : ∀ p x, Has (wArena arB) st2 p x → Pend psT x →
        (∃ k, ar.nodes.val[x]? = some (.Val k)) → Ret p := by
      intro p x hr hp ⟨n, hn⟩
      obtain ⟨e, he, -, u, hu, rfl⟩ := id hp
      exact BeamcProofs.CertCheck.BarRetReg.result_place R run onlyB faB0 ba1 fa1.2.2.2.1
        (fun r h => BeamcProofs.CertCheck.RetWord.not_pend_of_reg pf fa h ⟨n, hn, rfl⟩ hp) (pf.1.mono g01)
        (fun h => h hp) (prefix_getElem? pre1 hn)
        (by cases p with
            | reg r => obtain ⟨e, he, h1, h2⟩ := hr; exact ⟨e, by rw [hcs_regs] at he; exact he, h1, h2⟩
            | ctx off => obtain ⟨e, he, h1, h2⟩ := hr; exact ⟨e, by rw [hcs_mem] at he; exact he, h1, h2⟩)
    have up2 : ∀ {p x}, Has (wArena arB) st2 p x → Has (wArena ar2) st2 p x := fun h => h.mono (wArena_prefix gB2.1)
    -- the returned word
    have retP : ∀ p, ∀ y ∈ res.val, Has (wArena arB) st2 p y.val → ∀ k, (wArena arB)[y.val]? = some (.Val k) →
        ∃ t x, excVn psT ps' npin vn y.val = some (t, x) ∧
          LaneRepr (heapView X.arch X.prog σt') t (p.word pin.ctx R') x := by
      intro p y hm hhas k hkB
      rcases l1.2.2.2 y hm with hin | hnew
      · have hp : Pend psT y.val := by
          rcases bp.1 with h0 | ⟨e', he', hes, rfl⟩
          · rw [h0] at hin; cases hin
          · exact ⟨e', he', fun b hb hbs => once b hb (hbs.trans hes), y, hin, rfl⟩
        have hrx := up2 hhas
        rcases pv y.val hp with ⟨j, hj⟩ | ⟨n, hvx, -, hvn⟩
        · exfalso
          have hjB := BeamcProofs.CertCheck.SegStep.wArena_plain (prefix_getElem? (pre1.trans gB.1) hj) (by simp [decodeLeaf])
          rw [hkB] at hjB; cases hjB
        have hq : Ret p := retOf p y.val hhas hp ⟨hvx.choose, hvx.choose_spec.1⟩
        rw [cxE p hq]
        have hty : X.f.val_types.val[n]? = some .Term ∨ X.f.val_types.val[n]? = some .Bool := by
          obtain ⟨m, hm1, hm2⟩ := hvx
          rw [← hm2]
          exact resTy _ hbar y hm m hm1
        have bat := BeamcProofs.CertCheck.RetWord.barAt_of hpc hsg ht hi hte fa2 uq2 ba pf pf2 hp hvx hrx
        rcases retW p hq with ⟨⟨x, hx⟩, hresT⟩ | ⟨hnv, -, hnoMap⟩ | ⟨bv, hbv, -, hresB⟩ |
            ⟨fl, flR, -, hbar11, -, -, -⟩
        · have htyT : X.f.val_types.val[n]? = some .Term := by
            obtain ⟨m, hm1, hm2⟩ := hvx; rw [← hm2]; exact hresT _ hbar y hm m hm1
          have rep : LaneRepr (H (i + 1)) .Term (wordAt X (RR ar0 w0 (i + 1)) p) x := by
            rw [hH, hRR]
            exact hx
          rw [BeamcProofs.CertCheck.RetWord.pwOf_valAt bat hrx htyT rep] at hvn
          have hl := (BeamcProofs.CertCheck.BootShape.laneValue_of_laneRepr rep).1
          exact ⟨_, x, excVn_some hvn, by rw [hl]; exact hx⟩
        · -- the call raised: no value, and the leaf means the raw word
          have hno : (pwOf X RR H ci pi ar0 w0).val n = none := by
            unfold Rets.val
            rw [BeamcProofs.CertCheck.RetWord.pwOf_at bat hrx]
            show BeamcProofs.CertCheck.RetWord.retVal X.f (H (i + 1)) (wordAt X (RR ar0 w0 (i + 1)) p) n = none
            unfold BeamcProofs.CertCheck.RetWord.retVal
            rw [dif_neg]
            rintro ⟨v, t, ht1, hr1⟩
            rcases hty with htyT | htyB
            · obtain rfl : t = .Term := Option.some.inj (ht1.symm.trans htyT)
              rw [hRR, hnv] at hr1
              exact BeamcProofs.Sim.FullRepr.not_theNonValue hr1
            · obtain rfl : t = .Bool := Option.some.inj (ht1.symm.trans htyB)
              rw [hRR, hnv] at hr1
              rcases hr1 with ⟨h0, -⟩ | ⟨h1, -⟩
              · unfold BeamcProofs.Sim.MachEv.theNonValue at h0; exact absurd h0 (by decide)
              · unfold BeamcProofs.Sim.MachEv.theNonValue at h1; exact absurd h1 (by decide)
          rw [hno] at hvn
          rcases vo.2.1 y.val hp with ⟨j, hj⟩ | ⟨n', w, hv', hw, hnp⟩
          · exfalso
            have hjB := BeamcProofs.CertCheck.SegStep.wArena_plain
              (prefix_getElem? (preY.trans (pre1.trans gB.1)) hj) (by simp [decodeLeaf])
            rw [hkB] at hjB; cases hjB
          have hw' := BeamcProofs.CertCheck.RetWord.pwRet_place (R := RR) (H := H) hpc hsg ht hi hte fa2 uq2 ba pf pf2
            p y.val n' w hrx hp (hv'.mono preY) hw
          have ew : w = BeamcProofs.Sim.MachEv.theNonValue := by rw [← hw', hRR, hnv]
          rw [ew] at hnp
          refine ⟨.I64, .i64 (Int64.ofInt BeamcProofs.Sim.MachEv.theNonValue.toInt), ?_, ?_⟩
          · unfold excVn
            rw [if_pos ⟨hp, ⟨_, hbar, y, hm, rfl⟩, hvn, .inl ⟨hnp, fun bar hb => by
              rw [hbar] at hb; cases hb; exact hnoMap⟩⟩, hnp]
            rfl
          · rw [hnv]
            rfl
        · have htyB : X.f.val_types.val[n]? = some .Bool := by
            obtain ⟨m, hm1, hm2⟩ := hvx; rw [← hm2]; exact hresB _ hbar y hm m hm1 (up2 hhas)
          have rep : LaneRepr (H (i + 1)) .Bool (wordAt X (RR ar0 w0 (i + 1)) p) (.bool bv) := by
            rw [hH, hRR, hbv]
            cases bv <;> simp [LaneRepr]
          rw [BeamcProofs.CertCheck.RetWord.pwOf_valAt bat hrx htyB rep] at hvn
          have hl := (BeamcProofs.CertCheck.BootShape.laneValue_of_laneRepr rep).1
          refine ⟨_, .bool bv, excVn_some hvn, ?_⟩
          rw [hl, hbv]
          cases bv <;> simp [LaneRepr]
        · -- branch-only `MapGetElements` miss: `excVn` maps an unvalued `dst` to its raw word (`.I64`);
          -- if `pwOf` happened to decode a valid term/bool word, `retVal` gives `LaneRepr` directly.
          obtain ⟨hop11, himm11, -⟩ := hbar11 _ hbar
          rcases hvn_eq : (pwOf X RR H ci pi ar0 w0).val n with _ | x
          · rw [hvn_eq] at hvn
            rcases vo.2.1 y.val hp with ⟨j, hj⟩ | ⟨n', w, hv', hw, hnp⟩
            · exfalso
              have hjB := BeamcProofs.CertCheck.SegStep.wArena_plain
                (prefix_getElem? (preY.trans (pre1.trans gB.1)) hj) (by simp [decodeLeaf])
              rw [hkB] at hjB; cases hjB
            have hw' := BeamcProofs.CertCheck.RetWord.pwRet_place (R := RR) (H := H) hpc hsg ht hi hte fa2 uq2 ba pf pf2
              p y.val n' w hrx hp (hv'.mono preY) hw
            refine ⟨.I64, .i64 (Int64.ofInt w.toInt), ?_, ?_⟩
            · unfold excVn
              rw [if_pos ⟨hp, ⟨_, hbar, y, hm, rfl⟩, hvn, .inr ⟨_, hbar, hop11, himm11, by simp [hnp]⟩⟩, hnp]
              rfl
            · rw [← hw', hRR]; rfl
          · rw [hvn_eq] at hvn
            have hrv : BeamcProofs.CertCheck.RetWord.retVal X.f (H (i + 1)) (wordAt X (RR ar0 w0 (i + 1)) p) n =
                some x := by
              have := hvn_eq
              unfold Rets.val at this
              rw [BeamcProofs.CertCheck.RetWord.pwOf_at bat hrx] at this
              exact this
            unfold BeamcProofs.CertCheck.RetWord.retVal at hrv
            split at hrv
            · rename_i hex
              obtain ⟨t', ht', hr'⟩ := Classical.choose_spec hex
              simp only [Option.some.injEq] at hrv
              have hr'' : BeamcProofs.Sim.LaneRepr (H (i + 1)) t' (wordAt X (RR ar0 w0 (i + 1)) p) x :=
                hrv ▸ hr'
              rw [hH, hRR] at hr''
              have hvn' : vn y.val = some (BeamcProofs.SsaSym.valLane x, x) := by
                simpa only [Option.map_some] using hvn
              have htl : t' = BeamcProofs.SsaSym.valLane x :=
                (BeamcProofs.CertCheck.BootShape.laneValue_of_laneRepr hr'').1.symm
              exact ⟨t', x, htl ▸ excVn_some hvn', hr''⟩
            · cases hrv
      · obtain ⟨lo, hi1⟩ := hnew fa1.2.2.1
        obtain ⟨n, hn⟩ := l1.2.2.1 fa1.2.2.1 _ _ lo (List.getElem?_eq_getElem hi1)
        have h1 : ar1.nodes.val[y.val]? = some (.Fresh n) := by rw [List.getElem?_eq_getElem hi1, hn]
        have h2 := BeamcProofs.CertCheck.Rebuild.w_plain (prefix_getElem? gB.1 h1) (by simp [decodeLeaf])
        rw [hkB] at h2
        simp [ofExtracted] at h2
    have hMvB : ∀ m ∈ stB.moved.val, m.1.val ≤ stB.epoch.val := by
      have hm1 := (TagsWalk.step_facts stepB).2.1
      have he1 := stepB.2.2.2.2.1
      have hm0 := (TagsWalk.step_facts ss.1).2.1
      have he0 := ss.1.2.2.2.2.1
      rw [hm1, hm0, he1, he0]
      exact (BeamcProofs.CertCheck.MovedRec.tgtAt_upTo R ht hr).1
    have noFact : ∀ t ∈ (alloc.vec.Vec.deref terms).val, (∃ k, ar1.nodes.val[t.val]? = some (.Fresh k)) →
        (∀ e ∈ stB0.tags.val, e.1 ≠ t) ∧ (∀ e ∈ stB0.sizes.val, e.1 ≠ t) := by
      rintro t htm ⟨k, hkf⟩
      have ht_ge : ar.nodes.val.length ≤ t.val := tnew t htm ⟨k, hkf⟩
      have ht_lt : t.val < arB.nodes.val.length :=
        lt_of_lt_of_le (List.getElem?_eq_some_iff.mp hkf).1 gB.1.length_le
      have heq_st := barrier_base run out ⟨op', imm', args', ro, es ▸ hk, hcol'⟩
      obtain ⟨vv, T, G, Z, Mv, Pa, C, hstA, ⟨-, hrec⟩, ch, -, -, -, -, -, hregOK, hG, -, hZ, -⟩ := out
      obtain ⟨-, nw, hMvEq, hnw⟩ := hrec
      have htg : stB0.tags = G := by rw [hcs0]; dsimp only; rw [heq_st.2.2.2.2.2.2.1, hstA]
      have hsz : stB0.sizes = Z := by rw [hcs0]; dsimp only; rw [heq_st.2.2.2.2.2.2.2.1, hstA]
      have hmv_ge : ∀ ep' w x, ep'.val = stB.epoch.val + 1 → (ep', w, x) ∈ Mv.val → arB.nodes.val.length ≤ x.val := by
        intro ep' w x hep' hmem
        rw [hMvEq] at hmem
        rcases List.mem_append.mp hmem with hold | hnew
        · have hle : ep'.val ≤ stB.epoch.val := hMvB (ep', w, x) hold
          rw [hep'] at hle; omega
        · rcases hnw _ hnew with ⟨_, hne, j, hj1, hj2, he1, he2, _⟩ | ⟨-, -, -, -, hge0, -⟩
          · have hrk := hregOK j hj1 hj2
            rcases hrk.2 with ⟨heq, -⟩ | hf
            · exfalso; exact hne (by rw [← he1, ← he2]; exact heq.symm)
            · rw [he2] at hf; exact (hf faA.2.2.1).1
          · exact hge0 faA.2.2.1
      refine ⟨fun e he heq => ?_, fun e he heq => ?_⟩
      · rw [htg] at he
        rcases hG e he with ⟨heB, _⟩ | ⟨ep', w, sz, hep', hm, _, _⟩
        · have he0 : e ∈ st.tags.val := by rw [← (TagsWalk.step_facts stepB).1.1]; exact heB
          have := nf.tagsIn e he0
          subst heq; omega
        · have := hmv_ge ep' w e.1 hep' hm
          subst heq; omega
      · rw [hsz] at he
        rcases hZ e he with ⟨heB, _⟩ | ⟨ep', w, tag, hep', hm, _, _⟩
        · have he0 : e ∈ st.sizes.val := by rw [← (TagsWalk.step_facts stepB).1.2]; exact heB
          have := nf.sizesIn e he0
          subst heq; omega
        · have := hmv_ge ep' w e.1 hep' hm
          subst heq; omega
    -- a place that holds a new term result is one the call returns in, and no `ctx` word
    have retF : ∀ p, ∀ t ∈ (alloc.vec.Vec.deref terms).val, (∃ k, ar1.nodes.val[t.val]? = some (.Fresh k)) →
        Has (wArena arB) st2 p t.val → Ret p := by
      rintro p t htm ⟨k, hf⟩ hr
      rcases noF with noF0 | ⟨_, _, mgf, resSub, _, noFreshT⟩
      · have valsVal' : ∀ t ∈ vals.val, ∃ k, ar.nodes.val[t.val]? = some (.Val k) := by
          intro t ht
          rcases valsVal t ht with hV | ⟨j, hj⟩
          · exact hV
          · rcases bp.1 with h0 | ⟨e, he, hes, rfl⟩
            · rw [h0] at ht; cases ht
            · exact absurd hj (noF0 e he hes t ht j)
        have hfB : (wArena arB)[t.val]? = some (.Fresh k) :=
          BeamcProofs.CertCheck.SegStep.wArena_plain (prefix_getElem? gB.1 hf) (by simp [decodeLeaf])
        exact BeamcProofs.CertCheck.BarRetReg.newResult_place R run onlyB l1 valsVal' ba faB0.2.2.1 fa1.2.2.1 fa1.2.2.2.1
          (dm (bp.2.2.1 t htm)) ⟨k, hf⟩
          (BeamcProofs.CertCheck.BarPlace.carry_ne out faB.2.2.1 faA.2.2.1
            (by simpa [wArena, List.length_map] using (List.getElem?_eq_some_iff.mp hfB).1) (.inr ⟨k, hfB⟩)
            fun k' hk' => by rw [hfB] at hk'; cases hk')
          (by cases p with
              | reg r => obtain ⟨e, he, h1, h2⟩ := hr; exact ⟨e, by rw [hcs_regs] at he; exact he, h1, h2⟩
              | ctx off => obtain ⟨e, he, h1, h2⟩ := hr; exact ⟨e, by rw [hcs_mem] at he; exact he, h1, h2⟩)
      · exact absurd ⟨k, hf⟩ (terms_noFresh_mapGet bp mgf.1 mgf.2.1 (resSub _ hbar) valsVal fa1 t htm)
    have heldF : ∀ t ∈ (alloc.vec.Vec.deref terms).val, (∃ k, ar1.nodes.val[t.val]? = some (.Fresh k)) →
        ∃ e ∈ stB0.regs.val, e.2 = t := by
      intro t htm hf
      obtain ⟨p, hp⟩ := resHeld t (bp.2.2.1 t htm)
      have hpB := hp.mono (wArena_prefix gB.1)
      have hst1eq : st1' = st1 := (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj (Result.ok_injective (hfin'.symm.trans hfin))).2).2).1
      have hp2 : Has (wArena arB) st2 p t.val := by
        cases p with
        | reg r => obtain ⟨e, he, h1, h2⟩ := hpB; exact ⟨e, by rw [hcs_regs, ← hst1eq]; exact he, h1, h2⟩
        | ctx off => obtain ⟨e, he, h1, h2⟩ := hpB; exact ⟨e, by rw [hcs_mem, ← hst1eq]; exact he, h1, h2⟩
      cases p with
      | reg r =>
        obtain ⟨e, he, -, h2⟩ := hp
        exact ⟨e, by rw [hcs0]; dsimp only; rw [← hst1eq]; exact he, UScalar.eq_of_val_eq h2⟩
      | ctx off => exact absurd hf (noFresh (memNamed off (retF _ t htm hf (by
          have hst1eq : st1 = st1' := (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj (Result.ok_injective (hfin.symm.trans hfin'))).2).2).1
          rw [← hst1eq] at hpB
          obtain ⟨e, he, h1, h2⟩ := hpB
          exact ⟨e, by rw [hcs_mem]; exact he, h1, h2⟩))) t htm)
    have hu_tgt : ∀ m ∈ y.2.1.moved.val, m.1.val ≤ y.2.1.epoch.val :=
      (BeamcProofs.CertCheck.MovedRec.tgtAt_upTo R ht hr).1
    have retT : ∀ t ∈ (alloc.vec.Vec.deref terms).val, (∃ k, ar1.nodes.val[t.val]? = some (.Fresh k)) →
        ∃ w x, barPin ps' npin fz st2 R' mv t.val = some w ∧
          BeamcProofs.Sim.LaneRepr (heapView X.arch X.prog σt') .Term w x ∧
          BeamcProofs.CertCheck.FactDefs.ObjFacts stB0 t x := by
      intro t ht hf
      obtain ⟨e, he, rfl⟩ := heldF t ht hf
      have hr : ∃ r, RegHolds st2 r e.2.val := ⟨e.1.val, e, by rw [hst2_fields.1]; exact he, rfl, rfl⟩
      have np : ¬ Pend ps' e.2.val := fun p => by
        obtain ⟨e', he', -, u, hu, heu⟩ := p.of_push hrb hbs
        have hlt : u.val < ar.nodes.val.length := by
          rcases rv e' he' u hu with ⟨_, hk⟩ | ⟨_, hj⟩
          · exact (List.getElem?_eq_some_iff.mp hk).1
          · exact (List.getElem?_eq_some_iff.mp hj).1
        have hge := tnew e.2 ht hf
        omega
      obtain ⟨x, hx⟩ : ∃ x, BeamcProofs.Sim.LaneRepr (heapView X.arch X.prog σt') .Term
          (wordAt X R' (.reg (Classical.choose hr))) x := by
        rcases retW (.reg (Classical.choose hr))
            (retF (.reg (Classical.choose hr)) e.2 ht hf (Classical.choose_spec hr)) with h | hn | ⟨_, _, hn, -⟩ | ⟨flag, flagReg, hfl_w, hflB, -, -, -⟩
        · exact h.1
        · exact absurd hf (noFresh hn.2.1 e.2 ht)
        · exact absurd hf (noFresh hn e.2 ht)
        · rcases noF with noF0 | ⟨flag', _, mgf', resSub', -, -⟩
          · by_cases hex : ∃ e ∈ psT.bar_res.val, e.1 = step
            · exact absurd hf (noFresh (.inr hex) e.2 ht)
            · have hv_nil : vals.val = [] := by
                rcases bp.1 with h0' | ⟨e', he', hst', -⟩
                · exact h0'
                · exact absurd ⟨e', he', hst'⟩ hex
              have ⟨kf, hfw⟩ := hfl_w.resolve_right hex
              have hfn : ar.nodes.val[flag.val]? = some (.Fresh kf) := by
                rw [BeamcProofs.CertCheck.PathValBridge.wArena_getElem?] at hfw
                cases hn : ar.nodes.val[flag.val]? with
                | none => simp [hn] at hfw
                | some n =>
                  rw [hn] at hfw
                  simp only [Option.map_some, Option.some.injEq] at hfw
                  cases n <;> simp [ofExtractedLeaf, decodeLeaf, ofExtracted] at hfw
                  · exact congrArg (fun x => some (BeamcCore.Opt.ssa_sym.sym.Node.Fresh x)) hfw
                  · split at hfw <;> [cases hfw; split at hfw <;> [cases hfw; split at hfw <;> cases hfw]]
              have hmem_fl : flag ∈ res.val := List.mem_of_getElem? (hflB _ hbar).2.2
              rcases l1.2.2.2 flag hmem_fl with h | h
              · rw [hv_nil] at h; cases h
              · have hge := (h fa1.2.2.1).1
                have hlt := (List.getElem?_eq_some_iff.mp hfn).1
                omega
          · exact absurd hf (terms_noFresh_mapGet bp mgf'.1 mgf'.2.1 (resSub' _ hbar) valsVal fa1 e.2 ht)
      exact ⟨_, x, by unfold barPin; rw [if_neg np, dif_pos hr]; rfl, hx, by
        obtain ⟨vv', T', G', Z', Mv', Pa', C', hstA', ⟨-, recd'⟩, ch', hep', -, -, g12', hlen', hreg', hG', -, hZ', -⟩ := out
        obtain ⟨-, -, ⟨Tnk', -, hTnk', hne'⟩, -, wi', ⟨v1', -, est3'⟩, -⟩ := run
        rw [hTnk' op' imm' args' ro (es ▸ hk) hcol'] at hne'
        obtain ⟨ie', ve', -, -, estN'⟩ := BeamcProofs.CertCheck.FinishBarrier.new_epoch_eq hne'
        have htags2 : stB0.tags = G' := by rw [hcs0]; dsimp only; rw [est3', wi'.2.1, estN', hstA']
        have hsizes2 : stB0.sizes = Z' := by rw [hcs0]; dsimp only; rw [est3', wi'.2.1, estN', hstA']
        have hge := tnew _ ht hf
        have hlt1 := (List.getElem?_eq_some_iff.mp hf.choose_spec).1
        have hnotMv : ∀ (ep' w : U32), ep'.val = stB.epoch.val + 1 → (ep', w, e.2) ∈ Mv'.val → False := by
          intro ep' w hep_e hm_e
          obtain ⟨nw', hMvEq', hnw'⟩ := recd'.2
          rw [hMvEq'] at hm_e
          rcases List.mem_append.mp hm_e with h0 | h1
          · have hle := hMvB _ h0; dsimp only at hle; omega
          · rcases hnw' _ h1 with ⟨_, hne0, j, hj, hj', he1, he2, _⟩ | ⟨-, -, -, -, hge_s, -⟩
            · dsimp only at he1 he2 hne0
              rcases (hreg' j hj hj').2 with ⟨heq, -⟩ | hfr
              · exact absurd (by rw [← he1, ← heq, he2]) hne0
              · have hge_fr := (hfr (BeamcProofs.CertCheck.LiveWalk.ovf_of_grows gA2 faB0.2.2.1)).1
                have hgB_le := gB.1.length_le
                rw [he2] at hge_fr; omega
            · have hge_s' := hge_s (BeamcProofs.CertCheck.LiveWalk.ovf_of_grows gA2 faB0.2.2.1)
              have hgB_le := gB.1.length_le
              dsimp only at hge_s'; omega
        refine ⟨?_, ?_⟩
        · intro tg htg heq
          rw [htags2] at htg
          rcases hG' tg htg with ⟨htg1, -⟩ | ⟨ep', w, _, hep_e, hm_e, -⟩
          · rw [ch'.1.2.2.2.2.2.2.2.2.1] at htg1
            have := nf.tagsIn tg htg1; rw [heq] at this; omega
          · rw [heq] at hm_e; exact False.elim (hnotMv ep' w hep_e hm_e)
        · intro sz hsz heq
          rw [hsizes2] at hsz
          rcases hZ' sz hsz with ⟨hsz1, -⟩ | ⟨ep', w, _, hep_e, hm_e, -⟩
          · rw [ch'.1.2.2.2.2.2.2.2.2.2.1] at hsz1
            have := nf.sizesIn sz hsz1; rw [heq] at this; omega
          · rw [heq] at hm_e; exact False.elim (hnotMv ep' w hep_e hm_e)⟩
    have known : ∀ E, CutEnvV X eC pin ma Zn npin y psT E →
        ViewFacts X.f Zn' (barPin ps' npin fz st2 R' mv) ar2 st2 (heapView X.arch X.prog σt') := by
      intro E hE
      have hvf := BeamcProofs.CertCheck.BarOpen.viewFacts_barrier (npin' := barPin ps' npin fz st2 R' mv)
        (hE.2.known.1.keep preY hterms (fun _ => rfl) (.of_eq (TagsWalk.step_facts ss.1).1)) pre1 run out
        (BeamcProofs.CertCheck.BarTerms.barTerms_at bp
          (fun t htm => (BeamcProofs.CertCheck.BarTerms.termRes_at R gcG ht (.inl hr) t htm).mono preY) resNodes)
        (fun a x h => (M.heap a x h).2)
        (fun t ht hf => by
          obtain ⟨w, x, hp, hr, ho⟩ := retT t ht hf
          exact ⟨w, x, hp, hr, ⟨fun e he h1 => ho.1 e (by rw [hcs0]; exact he) h1,
            fun e he h1 => ho.2 e (by rw [hcs0]; exact he) h1⟩⟩)
        ⟨op', imm', args', ro, es ▸ hk, hcol'⟩
        (fun t hmt hm => by
          obtain ⟨ep', w, tag, sz, hep', hmem, known0, hkt0, hmem0⟩ := hm
          have heq_st := barrier_base run out ⟨op', imm', args', ro, es ▸ hk, hcol'⟩
          have hmt' : t ∈ stB0.terms.val := by rw [hcs0]; exact hmt
          have out0 := out
          obtain ⟨vv, T, G, Z, Mv, Pa, C, hstA, ⟨⟨arL2, hl2_eq, fgL2, hcb⟩, hrec⟩, ch, hep0, -, hcar0, g12, hlen, hregOK, hG, -, hZ, -, hro⟩ := out
          have pBA : arB.nodes.val <+: arA.nodes.val := g12.1
          have noL2 : arL2.overflow = false := by
            cases hh : arL2.overflow
            · rfl
            · exact absurd (faA.2.2.1.symm.trans (fgL2.2.1 hh)) (by decide)
          have hstB0_moved : stB0.moved = Mv := by
            obtain ⟨-, -, ⟨Tnk, -, hTnk, hne⟩, -, wi, ⟨v1, -, est'⟩, -⟩ := run
            rw [hTnk op' imm' args' ro (es ▸ hk) hcol'] at hne
            obtain ⟨ie, ve, -, -, est2⟩ := FinishBarrier.new_epoch_eq hne
            obtain ⟨-, est3, -⟩ := wi
            rw [hcs0]; dsimp only; rw [est', est3, est2, hstA]
          have hstB0_mem : stB0.mem.val = cc.val ++ BeamcProofs.CertCheck.FinishBarrier.memWrites ws.val :=
            by rw [hcs0]; dsimp only; exact (barrier_base run out0 ⟨op', imm', args', ro, es ▸ hk, hcol'⟩).2.2.2.2.1
          have hmem_c : ∀ e ∈ stB0.mem.val, arB.nodes.val.length ≤ e.2.2.val → e.2.2.val < arB0.nodes.val.length → e ∈ cc.val := by
            intro e he hge hlt_e
            rw [hstB0_mem] at he
            rcases List.mem_append.mp he with hc | hmw
            · exact hc
            · exfalso
              obtain ⟨j', hj', -, hval⟩ := BeamcProofs.CertCheck.FinishBarrier.mem_memWrites.mp hmw
              have hwlen : ws.val.length = stp'.writes.val.length := run.2.2.2.2.2.2.1
              have hne_s : ws.val[j'].val ≠ ssa_sym.sym.NONE := by
                intro hnone
                have : e.2.2.val = 4294967295 := by rw [← hval, hnone]; exact BeamcProofs.CertCheck.Coh.none_val
                have := gB2.1.length_le; have := faB0.2.2.2.1; omega
              have hm_r := (run.2.2.2.2.2.2.2.1 j' hj' (hwlen ▸ hj')).2.2 hne_s
              rcases resNodes _ hm_r with ⟨k', hk'⟩ | ⟨k', hk'⟩ <;>
                (have hlt' := (List.getElem?_eq_some_iff.mp hk').1; rw [hval] at hlt'; have := gB.1.length_le; omega)
          have hstB_ep : stB.epoch = st.epoch := hep0
          have belowB : ∀ e0 ∈ stB.regs.val, e0.2.val < arB.nodes.val.length :=
            fun e0 he0 => (base _ (fun _ => ba1) (pf.1.mono g01)).1 faB.2.2.1 |>.2.1 _ _ ⟨e0, he0, rfl, rfl⟩
          obtain ⟨-, nw, hMvEq, hnw⟩ := hrec
          have hmnw : (ep', w, t) ∈ nw := by
            rw [hstA, hMvEq] at hmem
            rcases List.mem_append.mp hmem with h0 | h1
            · have hle : ep'.val ≤ stB.epoch.val := hMvB (ep', w, t) h0
              rw [hep'] at hle; omega
            · exact h1
          have hmemM : (ep', w, t) ∈ Mv.val := by rw [hstA] at hmem; exact hmem
          have hnp_t : ¬ Pend ps' t.val := by
            intro hp
            obtain ⟨e, he, -, u, hu, hux⟩ := hp.of_push hrb hbs
            have hge_t : arB.nodes.val.length ≤ t.val := by
              rcases hnw _ hmnw with ⟨_, hne0, j0, hj10, hj20, he10, he20, _⟩ | ⟨-, -, -, -, hge0, -⟩
              · rcases (hregOK j0 hj10 hj20).2 with ⟨heq, -⟩ | hf
                · exfalso; exact hne0 (by rw [← he10, ← he20]; exact heq.symm)
                · rw [he20] at hf; exact (hf faA.2.2.1).1
              · exact hge0 faA.2.2.1
            rcases rv e he u hu with ⟨k, hk⟩ | ⟨k, hk⟩ <;>
              (rw [hux] at hk
               have := (List.getElem?_eq_some_iff.mp hk).1
               have := pre1.length_le; have := gB.1.length_le
               omega)
          have hnp_none : (npin t.val).isSome = false := by
            obtain ⟨-, -, -, -, _, _, _, -, -, -, -, -, -, -, -, -, -, pn0, -⟩ := coh
            cases hnp : npin t.val with
            | none => rfl
            | some wv =>
              have hlt := (pn0 t.val wv hnp).1
              have := preB.length_le
              have hge_t : arB.nodes.val.length ≤ t.val := by
                rcases hnw _ hmnw with ⟨_, hne0, j0, hj10, hj20, he10, he20, _⟩ | ⟨-, -, -, -, hge0, -⟩
                · rcases (hregOK j0 hj10 hj20).2 with ⟨heq, -⟩ | hf
                  · exfalso; exact hne0 (by rw [← he10, ← he20]; exact heq.symm)
                  · rw [he20] at hf; exact (hf faA.2.2.1).1
                · exact hge0 faA.2.2.1
              dsimp only at hlt
              omega
          have moved_uniq_word : ∀ {ep1 ep2 w1 w2 b : U32},
              ep1.val = stB.epoch.val + 1 → ep2.val = stB.epoch.val + 1 →
              (ep1, w1, b) ∈ Mv.val → (ep2, w2, b) ∈ Mv.val →
              ∀ {Zn0} E0 ρ0 φ0, Coh Zn0 R arB stB E0 ρ0 φ0 → ρ0 w1.val = ρ0 w2.val := by
            intro ep1 ep2 w1 w2 b hep1' hep2' hm1 hm2 Zn0 E0 ρ0 φ0 hc0
            have hm1' : (ep1, w1, b) ∈ nw := by
              rw [hMvEq] at hm1
              rcases List.mem_append.mp hm1 with h0 | h1
              · have hle := hMvB _ h0; dsimp only at hle; omega
              · exact h1
            have hm2' : (ep2, w2, b) ∈ nw := by
              rw [hMvEq] at hm2
              rcases List.mem_append.mp hm2 with h0 | h1
              · have hle := hMvB _ h0; dsimp only at hle; omega
              · exact h1
            obtain ⟨-, -, hreg2⟩ := BeamcProofs.CertCheck.ApplyGc.loop2_spec hl2_eq
            rcases hnw _ hm1' with ⟨-, hne1, j1, hj1, hj1', h2B1, h2v1, -⟩ | ⟨-, -, -, -, hge1, u1, hunc1, hu11, hu12⟩
            · rcases hnw _ hm2' with ⟨-, -, j2, hj2, hj2', h2B2, h2v2, -⟩ | ⟨-, -, -, -, hge2, u2, -, -, hu22⟩
              · dsimp only at h2B1 h2v1 h2B2 h2v2
                have hge1' : arB.nodes.val.length ≤ b.val := by
                  rcases (hregOK j1 hj1 hj1').2 with ⟨heq, -⟩ | hf
                  · exact absurd (by rw [← h2B1, ← heq, h2v1]) hne1
                  · exact h2v1 ▸ (hf faA.2.2.1).1
                have fr := BeamcProofs.CertCheck.ApplyGc.loop2_fresh belowB hl2_eq noL2
                have hr1 : vv.val[j1].1 = stB.regs.val[j1].1 := (hregOK j1 hj1 hj1').1
                have hr2 : vv.val[j2].1 = stB.regs.val[j2].1 := (hregOK j2 hj2 hj2').1
                have hre := fr _ (List.getElem_mem hj1') vv.val[j2] (List.getElem_mem hj2')
                  (by rw [h2v1]; exact hge1') (by rw [h2v1, h2v2])
                have hj12 : j1 = j2 := by
                  have hsr := ((base _ (fun _ => ba1) (pf.1.mono g01)).1 faB.2.2.1).1
                  have hreg_eq : stB.regs.val[j1].1 = stB.regs.val[j2].1 := by rw [← hr1, ← hr2, hre]
                  by_contra hne_j
                  rcases Nat.lt_or_gt_of_ne hne_j with hlt | hgt
                  · have := (List.pairwise_iff_getElem.mp hsr) j1 j2 hj1 hj2 hlt
                    rw [hreg_eq] at this; exact Nat.lt_irrefl _ this
                  · have := (List.pairwise_iff_getElem.mp hsr) j2 j1 hj2 hj1 hgt
                    rw [hreg_eq] at this; exact Nat.lt_irrefl _ this
                subst hj12; rw [← h2B1, h2B2]
              · exfalso
                have hcb1 := (hcb rfl faA.2.2.1).1 (u2.1, 8#u8, b) hu22 (hge2 faA.2.2.1)
                dsimp only at hcb1 h2v1
                rcases (hreg2 j1 hj1 hj1').2 with ⟨heq, -⟩ | hf
                · exact absurd (by rw [← h2B1, ← heq, h2v1]) hne1
                · obtain ⟨k', hk'⟩ := (hf noL2).2
                  have hlt_r := (List.getElem?_eq_some_iff.mp hk').1
                  rw [h2v1] at hlt_r; omega
            · rcases hnw _ hm2' with ⟨-, hne2, j2, hj2, hj2', h2B2, h2v2, -⟩ | ⟨-, -, -, -, hge2, u2, hunc2, hu21, hu22⟩
              · exfalso
                have hcb1 := (hcb rfl faA.2.2.1).1 (u1.1, 8#u8, b) hu12 (hge1 faA.2.2.1)
                dsimp only at hcb1 h2v2
                rcases (hreg2 j2 hj2 hj2').2 with ⟨heq, -⟩ | hf
                · exact absurd (by rw [← h2B2, ← heq, h2v2]) hne2
                · obtain ⟨k', hk'⟩ := (hf noL2).2
                  have hlt_r := (List.getElem?_eq_some_iff.mp hk').1
                  rw [h2v2] at hlt_r; omega
              · have hge1' : arB.nodes.val.length ≤ b.val := hge1 faA.2.2.1
                obtain ⟨i1, hi1, hi1_eq⟩ := List.getElem_of_mem hu12
                obtain ⟨i2, hi2, hi2_eq⟩ := List.getElem_of_mem hu22
                have hij : i1 = i2 := (hcb rfl faA.2.2.1).2 i1 i2 hi1 hi2
                  (by rw [hi1_eq]; exact hge1') (by rw [hi2_eq]; exact hge1')
                  (by rw [hi1_eq, hi2_eq])
                have hu_eq : u1.1 = u2.1 := by
                  subst hij
                  exact (Prod.mk.inj (hi1_eq.symm.trans hi2_eq)).1
                dsimp only at hu11 hu21
                rw [← hu11, ← hu21, ← hunc1.2.2.1 E0 ρ0 φ0 hc0, ← hunc2.2.2.1 E0 ρ0 φ0 hc0, hu_eq]
          have rep_of_known : ∀ {Zn0} {E0 : WEnv} {ρ0 : Nat → BitVec 64} {φ0 : Nat → FlagState}
              (hc0 : Coh Zn0 R arB stB E0 ρ0 φ0) (hP0 : CutEnvV X eC pin ma Zn0 npin y psT E0)
              (cv0 : Cov E0.live arB stB) (vw0 : E0.view.Le (heapView X.arch X.prog σt))
              (evn0 : E0.valNode = vn) (pn0 : ∀ b ∈ st.terms.val, ∀ wv, npin b.val = some wv → ρ0 b.val = wv)
              {known1 : alloc.vec.Vec (U32 × U64 × I64)} {w1 : U32} {tag1 : U64} {sz1 : I64},
              certcheck_mach.known_terms ar1 st = ok known1 → (w1, tag1, sz1) ∈ known1.val →
              ∃ x, FullRepr (heapView X.arch X.prog σt) (ρ0 w1.val) x ∧
                BeamcProofs.CertCheck.FactDefs.ObjFacts st w1 x := by
            intro Zn0 E0 ρ0 φ0 hc0 hP0 cv0 vw0 evn0 pn0 known1 w1 tag1 sz1 hkt1 hmem1
            have held0 : ∀ b ∈ st.terms.val, ∃ x, FullRepr E0.view (ρ0 b.val) x ∧
                BeamcProofs.CertCheck.FactDefs.ObjFacts st b x := fun b hbt => by
              have hbtY : b ∈ y.2.1.terms.val := by rwa [← hterms]
              rcases hP0.2.known.1.2 b hbtY with ⟨u, hu, ty⟩ | ⟨_, wv, x, hnp, hlr, ho⟩
              · have hvl0 := BeamcProofs.CertCheck.PendFree.val_isValue (prefix_getElem? preY hu)
                have hvlB := BeamcProofs.CertCheck.PendFree.val_isValue (prefix_getElem? (preY.trans preB) hu)
                have hlive : E0.live b.val :=
                  cv0 b.val (.inl (.inr (.inr (.inr (.inr ⟨b, by rw [stepB.2.2.2.2.2.2.2.1]; exact hbt, rfl⟩)))))
                    arB ⟨List.prefix_refl _, id⟩ faB.2.2.1 faB.2.2.2.1 faB.1 b.val .refl hvlB
                obtain ⟨t', x, hvn', hr'⟩ := hc0.pv.value b.val hlive hvlB
                have hnp_b : ¬ Pend psT b.val :=
                  pf.1 b.val (.inl (.inr (.inr (.inr (.inr ⟨b, hbt, rfl⟩))))) ar ⟨List.prefix_refl _, id⟩
                    fa.2.2.1 fa.2.2.2.1 fa.1 b.val .refl hvl0
                have hvnE := hvn'
                rw [evn0] at hvnE
                have htEq : t' = .Term :=
                  BeamcProofs.CertCheck.BranchFactsOf.termLeaf_lane R gcG hA ht hr vo.1 lane hu ty hvnE
                subst htEq
                exact ⟨x, hr', nf.val b x hvl0 hvnE⟩
              · have hpw : ρ0 b.val = wv := pn0 b hbt wv hnp
                exact ⟨x, by rw [hpw]; exact hlr, ho.keep (.of_eq (TagsWalk.step_facts ss.1).1)⟩
            have hkm1 := FinishBarrier.known_terms_mem_full hkt1 (w1, tag1, sz1) hmem1
            have hik1 := FinishBarrier.known_terms_is_known hkt1 (w1, tag1, sz1) hmem1
            have hlf1 := FinishBarrier.known_terms_is_load_or_fresh hkt1 (w1, tag1, sz1) hmem1
            by_cases hw_mem_T : w1 ∈ st.terms.val
            · obtain ⟨x, hr', ho'⟩ := held0 w1 hw_mem_T
              exact ⟨x, BeamcProofs.Sim.FullRepr.mono vw0 hr', ho'⟩
            · have ⟨hnt, hnz⟩ := hkm1.2.1.resolve_left hw_mem_T
              have hobj0 : ∀ x, BeamcProofs.CertCheck.FactDefs.ObjFacts st w1 x := fun x =>
                ⟨fun e he hEq => absurd hEq (hnt e he), fun e he hEq => absurd hEq (hnz e he)⟩
              rcases (BeamcProofs.CertCheck.CmpOperands.known_cases hik1).2 with hwT | hf | hi | hl
              · exact absurd (by simpa [BeamcProofs.Ssa.deref_val] using hwT) hw_mem_T
              · obtain ⟨m0, hm0, hw0⟩ := hP0.2.view
                rw [hP0.2.epoch, hep] at hm0
                have hr_w := BeamcProofs.CertCheck.FieldVal.isField_repr hf
                  (BeamcProofs.CertCheck.Coh.PathVal.of_prefix (wArena_prefix gB.1) hc0.pv) hm0 hw0 held0
                obtain ⟨x, hr'⟩ := hr_w
                exact ⟨x, BeamcProofs.Sim.FullRepr.mono vw0 hr', hobj0 x⟩
              · obtain ⟨_, hk', -⟩ := BeamcProofs.CertCheck.CmpOperands.imm_repr hi
                rcases hlf1 with ⟨_, _, hnd⟩ | ⟨_, hnd⟩ <;> rw [hk'] at hnd <;> cases hnd
              · unfold certcheck_mach.is_literal at hl
                obtain ⟨n, hn, hb⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hl
                have hk' := BeamcProofs.CertCheck.ArenaOk.get_ok hn
                cases n with
                | Literal _ =>
                  rcases hlf1 with ⟨_, _, hnd⟩ | ⟨_, hnd⟩ <;> rw [hk'] at hnd <;> cases hnd
                | _ => simp at hb
          rcases hnw _ hmnw with ⟨_, hne, j, hj1, hj2, he1, he2, hroot⟩ | ⟨-, -, -, -, hge0, u, hunc, hu1, hu2⟩
          swap
          · -- uncarried root stack slot branch
            have ht_ge : arB.nodes.val.length ≤ t.val := hge0 faA.2.2.1
            have noB : arB.overflow = false := faB.2.2.1
            have hslot_fr : ∃ kf, arA.nodes.val[t.val]? = some (.Fresh kf) := by
              rcases hcar0 rfl (u.1, 8#u8, t) hu2 with
                ⟨-, -, -, -, -, -, w', hw', -⟩ | ⟨-, -, ⟨r, -, -, hn⟩, -⟩ | ⟨-, -, -, -, -, -, -, hvs⟩ | ⟨-, -, -, -, hfr⟩
              · have := (List.getElem?_eq_some_iff.mp hw').1
                simp only [wArena, List.length_map] at this; omega
              · have := (List.getElem?_eq_some_iff.mp (hn noB)).1
                simp only [wArena, List.length_map] at this; omega
              · rcases hvs noB with ⟨hv, -⟩ | ⟨hsv, -⟩
                · cases hw' : (wArena arB)[t.val]? with
                  | none => simp [hw'] at hv
                  | some w' =>
                    have := (List.getElem?_eq_some_iff.mp hw').1
                    simp only [wArena, List.length_map] at this; omega
                · obtain ⟨w', hw', -⟩ := hsv _ .refl
                  have := (List.getElem?_eq_some_iff.mp hw').1
                  simp only [wArena, List.length_map] at this; omega
              · obtain ⟨-, -, kf, hkf⟩ := hfr faA.2.2.1
                exact ⟨kf, hkf⟩
            obtain ⟨kf, hkfA⟩ := hslot_fr
            have hkf2 : arB0.nodes.val[t.val]? = some (.Fresh kf) := prefix_getElem? gA2.1 hkfA
            refine ⟨.inl ⟨kf, hkf2⟩, ?_⟩
            have hcb1 := (hcb rfl faA.2.2.1).1 (u.1, 8#u8, t) hu2 ht_ge
            have hno_regB0 : ¬ ∃ r', RegHolds stB0 r' t.val := by
              rintro ⟨r', e', he', he1', he2'⟩
              obtain ⟨-, -, ⟨Tnk, -, hTnk, hne'⟩, -, wi, ⟨v1, -, est'⟩, hwsLen, hws, -⟩ := run
              rw [hTnk op' imm' args' ro (es ▸ hk) hcol'] at hne'
              obtain ⟨ie, ve, -, -, est2⟩ := FinishBarrier.new_epoch_eq hne'
              have hr3 : RegHolds st3 r' t.val :=
                ⟨e', by rw [show st3.regs = stB0.regs from by rw [hcs0]; dsimp only; rw [est']]; exact he', he1', he2'⟩
              rcases wi.2.2.2.2 _ _ hr3 with ⟨⟨e2, he2, -, he22⟩, -⟩ | ⟨j', hj', hlj, -, hval⟩
              · have heV : e2 ∈ vv.val := by rw [est2, hstA] at he2; exact he2
                obtain ⟨j2, hlj2, hje2⟩ := List.mem_iff_getElem.mp heV
                have hlj2' : j2 < stB.regs.val.length := by rw [← hlen]; exact hlj2
                have he2_t : vv.val[j2].2 = t := by rw [hje2]; exact UScalar.eq_of_val_eq he22
                obtain ⟨-, -, hreg2⟩ := BeamcProofs.CertCheck.ApplyGc.loop2_spec hl2_eq
                rcases (hreg2 j2 hlj2' hlj2).2 with ⟨heq, -⟩ | hf
                · have hb_lt := belowB _ (List.getElem_mem hlj2')
                  have : vv.val[j2].2.val = stB.regs.val[j2].2.val := congrArg UScalar.val heq
                  rw [he2_t] at this; omega
                · obtain ⟨k', hk'⟩ := (hf noL2).2
                  have hlt_r := (List.getElem?_eq_some_iff.mp hk').1
                  dsimp only at hcb1
                  rw [he2_t] at hlt_r
                  omega
              · rcases hval with ⟨hne', heq⟩ | ⟨-, hge'⟩
                · have hmem_r : ws.val[j'].val ∈ (alloc.vec.Vec.deref res).val := (hws j' hlj (by omega)).2.2 hne'
                  have hlt_r : ws.val[j'].val.val < ar1.nodes.val.length := by
                    rcases resNodes _ hmem_r with ⟨k, hk⟩ | ⟨k, hk⟩
                    · exact (List.getElem?_eq_some_iff.mp hk).1
                    · exact (List.getElem?_eq_some_iff.mp hk).1
                  have := gB.1.length_le; omega
                · rcases hge' with hge' | hovf
                  · have hltA : t.val < arA.nodes.val.length := (List.getElem?_eq_some_iff.mp hkfA).1
                    omega
                  · rw [faB0.2.2.1] at hovf; cases hovf
            have hmv_slot : mv t.val = some (R'.mem.read64 (BeamcProofs.CertCheck.CutWalk.evalSp pin.sp (wArena arB0) u.1.val)) := by
              have hspB0 : BeamcProofs.CertCheck.HomesSp.SpTerm (wArena arB0) u.1.val :=
                BeamcProofs.CertCheck.HomesSp.SpTerm.up (wArena_prefix (gBA.1.trans gA2.1)) hunc.2.1.2
              have hexS : (∃ k, arB0.nodes.val[t.val]? = some (.Fresh k)) ∧
                  (∃ ep' w0 b, b.val = t.val ∧ ep'.val = st.epoch.val + 1 ∧ (ep', w0, b) ∈ stB0.moved.val) ∧
                  ∃ e ∈ stB0.mem.val, e.2.1 = 8#u8 ∧ e.2.2.val = t.val ∧
                    BeamcProofs.CertCheck.HomesSp.SpTerm (wArena arB0) e.1.val :=
                ⟨⟨kf, hkf2⟩, ⟨ep', w, t, rfl, by rw [← hstB_ep]; exact hep', by rw [hstB0_moved]; exact hmemM⟩,
                  (u.1, 8#u8, t), by rw [hstB0_mem]; exact List.mem_append_left _ hu2, rfl, rfl, hspB0⟩
              dsimp only [mv]
              rw [dif_pos hexS]
              obtain ⟨hm_c, h8_c, he2_c, -⟩ := Classical.choose_spec hexS.2.2
              have hm_c' := hmem_c _ hm_c (he2_c.symm ▸ ht_ge) (he2_c.symm ▸ (List.getElem?_eq_some_iff.mp hkf2).1)
              obtain ⟨i1, hi1, hci1⟩ := List.getElem_of_mem hm_c'
              obtain ⟨i2, hi2, hci2⟩ := List.getElem_of_mem hu2
              have hij : i1 = i2 := (hcb rfl faA.2.2.1).2 i1 i2 hi1 hi2
                (by rw [hci1, he2_c]; exact ht_ge) (by rw [hci2]; exact ht_ge)
                (UScalar.eq_of_val_eq (by rw [hci1, hci2, he2_c]))
              have he1_eq : (Classical.choose hexS.2.2).1 = u.1 := by
                subst hij
                have : Classical.choose hexS.2.2 = (u.1, 8#u8, t) := by rw [← hci1, hci2]
                rw [this]
              rw [he1_eq]
            have nnB : NoNewVal (wArena ar1) (wArena arB) :=
              ((nn2.split (wArena_prefix g01.1) (wArena_prefix (gB.1.trans gB2.1))).2.split
                (wArena_prefix gB.1) (wArena_prefix gB2.1)).1
            have c1d : CohAtP (CutEnvV X eC pin ma Zn npin y psT) Zn R (heapView X.arch X.prog σt) cm ma vn
                (fun x => (fz x).or (npin x)) ps'.lits (ar1, st) :=
              ⟨c1.1, c1.2.1, c1.2.2.1, fun p hp => c1.2.2.2.1 p (hsub p hp),
                let ⟨E0, ρ0, φ0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := c1.2.2.2.2
                ⟨E0, ρ0, φ0, h1, h2, h3, fun p hp => h4 p (hsub p hp), fun p hp => h5 p (hsub p hp),
                  h6, h7, h8, h9, h10, h11, h12⟩⟩
            have cB := ch.2.2 faB nnB hP c1d
            obtain ⟨-, -, -, -, E0, ρ0, φ0, hc0, -, cv0, -, -, vw0, -, -, -, evn0, pn0, hP0⟩ := cB
            have he_val : BeamcProofs.CertCheck.CutWalk.evalSp pin.sp (wArena arB0) u.1.val = ρ0 u.1.val := by
              have hsp0 : E0.spEntry = pin.sp := hP0.1.1.2.1
              rw [evalSp_eq_prefix (wArena_prefix (gBA.1.trans gA2.1)) u.1.val hunc.2.1.2]
              exact BeamcProofs.CertCheck.CutWalk.evalSp_eq faB.1 hc0.pv hsp0 u.1.val hunc.2.1.2
            obtain ⟨ad_u, hm_ro, hg_ad⟩ := hunc.2.2.2.1
            obtain ⟨hmt_ad, hnf_ad⟩ := slotTree ad_u 8#u8 hm_ro
            have hgv := hg_ad.2 hmt_ad E0 ρ0 φ0 hc0
            unfold Coh.GoodV at hgv
            rw [ite_eq_right (by simp [hnf_ad])] at hgv
            have hslot_eq : R.mem.read64 (ρ0 u.1.val) = ρ0 w.val := by
              have h1 := hunc.2.2.1 E0 ρ0 φ0 hc0
              rwa [hu1] at h1
            have pn0' : ∀ b ∈ st.terms.val, ∀ wv, npin b.val = some wv → ρ0 b.val = wv :=
              fun b hbt wv h =>
                have hlt_b : b.val < ar.nodes.val.length := by
                  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, pn_coh, -⟩ := coh
                  exact (pn_coh b.val wv h).1
                have hsn_b : BeamcProofs.CertCheck.Live.StateNode st b.val :=
                  .inr (.inr (.inr (.inr ⟨b, hbt, rfl⟩)))
                (pn0 b.val wv (by simp [hfz_none_of_state b.val hlt_b hsn_b, h])).2
            obtain ⟨g, -, -, gSlot⟩ := M.move
            have hrep_w := rep_of_known hc0 hP0 cv0 vw0 evn0 pn0' hkt0 hmem0
            obtain ⟨x, hrep_x, hobj_w⟩ := hrep_w
            have hrep_s := (gSlot arB stB E0 ρ0 φ0 preB faB hc0 hP0 ad_u 8#u8 hm_ro).2 x
              (by rw [← hgv, hslot_eq]; exact hrep_x)
            have hobj_t : BeamcProofs.CertCheck.FactDefs.ObjFacts stB0 t x := by
              have hstB0_G : stB0.tags = G :=
                (by rw [hcs0]; dsimp only; exact (barrier_base run out0 ⟨op', imm', args', ro, es ▸ hk, hcol'⟩).2.2.2.2.2.2.1.trans (by rw [hstA]))
              have hstB0_Z : stB0.sizes = Z :=
                (by rw [hcs0]; dsimp only; exact (barrier_base run out0 ⟨op', imm', args', ro, es ▸ hk, hcol'⟩).2.2.2.2.2.2.2.1.trans (by rw [hstA]))
              refine ⟨?_, ?_⟩
              · intro et htt hteq
                rw [hstB0_G] at htt
                rcases hG et htt with ⟨ht_old, -⟩ | ⟨ep1, w1, sz1, hep1, hm1, ⟨kn1, hkt1, hmem1⟩, hne1⟩
                · have hlt := nf.tagsIn et (by rw [← (TagsWalk.step_facts stepB).1.1]; exact ht_old)
                  have := pre1.length_le; have := gB.1.length_le; rw [hteq] at hlt; omega
                · have ew := moved_uniq_word hep1 hep' hm1 (by rwa [hteq]) E0 ρ0 φ0 hc0
                  obtain ⟨x1, hr1, ho1⟩ := rep_of_known hc0 hP0 cv0 vw0 evn0 pn0' hkt1 hmem1
                  have hx1 : x1 = x := BeamcProofs.Sim.FullRepr.functional hr1 (by rw [ew]; exact hrep_x)
                  subst hx1
                  have hkm1 := FinishBarrier.known_terms_mem_full hkt1 (w1, et.2, sz1) hmem1
                  rcases BeamcProofs.CertCheck.HeapZoneOf.fact_of_entry hkm1.2.2.1 with hmax | ⟨e, he, h1, h2⟩
                  · exact absurd hmax hne1
                  · have := ho1.1 e (by simpa [BeamcProofs.Ssa.deref_val] using he) h1
                    rwa [h2] at this
              · intro ez hsz_t hzeq
                rw [hstB0_Z] at hsz_t
                rcases hZ ez hsz_t with ⟨hz_old, -⟩ | ⟨ep1, w1, tag1, hep1, hm1, ⟨kn1, hkt1, hmem1⟩, hgt1⟩
                · have hlt := nf.sizesIn ez (by rw [← (TagsWalk.step_facts stepB).1.2]; exact hz_old)
                  have := pre1.length_le; have := gB.1.length_le; rw [hzeq] at hlt; omega
                · have ew := moved_uniq_word hep1 hep' hm1 (by rwa [hzeq]) E0 ρ0 φ0 hc0
                  obtain ⟨x1, hr1, ho1⟩ := rep_of_known hc0 hP0 cv0 vw0 evn0 pn0' hkt1 hmem1
                  have hx1 : x1 = x := BeamcProofs.Sim.FullRepr.functional hr1 (by rw [ew]; exact hrep_x)
                  subst hx1
                  have hkm1 := FinishBarrier.known_terms_mem_full hkt1 (w1, tag1, ez.2) hmem1
                  rcases BeamcProofs.CertCheck.HeapZoneOf.size_of_entry hkm1.2.2.2 with h1 | ⟨e, he, h1, h2⟩
                  · rw [h1] at hgt1; exact absurd hgt1 (by decide)
                  · obtain ⟨es', hes', hlen'⟩ := ho1.2 e (by simpa [BeamcProofs.Ssa.deref_val] using he) h1
                    exact ⟨es', hes', by rw [← h2]; exact hlen'⟩
            refine ⟨R'.mem.read64 (BeamcProofs.CertCheck.CutWalk.evalSp pin.sp (wArena arB0) u.1.val),
              x, ?_, by rw [he_val, hgv]; exact hrep_s,
              ⟨fun e he h1 => hobj_t.1 e (by rw [hcs0]; exact he) h1,
               fun e he h1 => hobj_t.2 e (by rw [hcs0]; exact he) h1⟩⟩
            unfold barPin
            have hno_reg2 : ¬ ∃ r', RegHolds st2 r' t.val := by simpa [RegHolds, hst2_fields.1] using hno_regB0
            rw [ite_eq_right hnp_t, dite_eq_right hno_reg2, ite_eq_right (by simp [hnp_none]), ite_eq_right hnp_t, hmv_slot]
          have hrk := hregOK j hj1 hj2
          rcases hrk.2 with ⟨heq, -⟩ | hf
          · exfalso; exact hne (by rw [← he1, ← he2]; exact heq.symm)
          obtain ⟨ht_ge, kf, hkfA⟩ := hf faA.2.2.1
          rw [he2] at hkfA ht_ge
          have hkf2 : arB0.nodes.val[t.val]? = some (.Fresh kf) := prefix_getElem? gA2.1 hkfA
          have hmv_ge : arB.nodes.val.length ≤ t.val := ht_ge
          refine ⟨.inl ⟨kf, hkf2⟩, ?_⟩
          -- Option 1: real post-GC word pin for moved node (RegHolds or mv)
          have hstB0_moved : stB0.moved = Mv := by
            obtain ⟨-, -, ⟨Tnk, -, hTnk, hne⟩, -, wi, ⟨v1, -, est'⟩, -⟩ := run
            rw [hTnk op' imm' args' ro (es ▸ hk) hcol'] at hne
            obtain ⟨ie, ve, -, -, est2⟩ := FinishBarrier.new_epoch_eq hne
            obtain ⟨-, est3, -⟩ := wi
            rw [hcs0]; dsimp only; rw [est', est3, est2, hstA]
          have hstB_ep : stB.epoch = st.epoch := hep0
          have hnc_t : ¬ ∃ e ∈ cc.val, arB.nodes.val.length ≤ e.2.2.val ∧ e.2.2.val = t.val := by
            rintro ⟨e, he, hge_e, hteq⟩
            have hcb1 := (hcb rfl faA.2.2.1).1 e he (hteq ▸ hge_e)
            obtain ⟨-, -, hreg2⟩ := BeamcProofs.CertCheck.ApplyGc.loop2_spec hl2_eq
            rcases (hreg2 j hj1 hj2).2 with ⟨heq, -⟩ | hf
            · exact absurd (by rw [← he1, ← heq, he2]) hne
            · obtain ⟨k', hk'⟩ := (hf noL2).2
              have hlt_r := (List.getElem?_eq_some_iff.mp hk').1
              rw [he2, ← hteq] at hlt_r; omega
          have moved_uniq' : ∀ {ep1 ep2 w1 w2 b : U32},
              b = t →
              ep1.val = stB.epoch.val + 1 → ep2.val = stB.epoch.val + 1 →
              (ep1, w1, b) ∈ Mv.val → (ep2, w2, b) ∈ Mv.val → w1 = w2 := by
            intro ep1 ep2 w1 w2 b hb_t hep1' hep2' hm1 hm2
            have hm1' : (ep1, w1, b) ∈ nw := by
              rw [hMvEq] at hm1
              rcases List.mem_append.mp hm1 with h0 | h1
              · have hle := hMvB _ h0; dsimp only at hle; omega
              · exact h1
            have hm2' : (ep2, w2, b) ∈ nw := by
              rw [hMvEq] at hm2
              rcases List.mem_append.mp hm2 with h0 | h1
              · have hle := hMvB _ h0; dsimp only at hle; omega
              · exact h1
            obtain ⟨-, hne1, j1, hj1', hj1'', h2B1, h2v1, -⟩ := (hnw _ hm1').resolve_right (by
              rintro ⟨-, -, -, -, hge1, u1, -, -, hu12⟩
              exact hnc_t ⟨(u1.1, 8#u8, b), hu12, hge1 faA.2.2.1, congrArg (·.val) hb_t⟩)
            obtain ⟨-, -, j2, hj2', hj2'', h2B2, h2v2, -⟩ := (hnw _ hm2').resolve_right (by
              rintro ⟨-, -, -, -, hge2, u2, -, -, hu22⟩
              exact hnc_t ⟨(u2.1, 8#u8, b), hu22, hge2 faA.2.2.1, congrArg (·.val) hb_t⟩)
            dsimp only at h2B1 h2v1 h2B2 h2v2
            have hge1 : arB.nodes.val.length ≤ b.val := by
              rcases (hregOK j1 hj1' hj1'').2 with ⟨heq, -⟩ | hf
              · exact absurd (by rw [← h2B1, ← heq, h2v1]) hne1
              · exact h2v1 ▸ (hf faA.2.2.1).1
            have fr := BeamcProofs.CertCheck.ApplyGc.loop2_fresh belowB hl2_eq noL2
            have hr1 : vv.val[j1].1 = stB.regs.val[j1].1 := (hregOK j1 hj1' hj1'').1
            have hr2 : vv.val[j2].1 = stB.regs.val[j2].1 := (hregOK j2 hj2' hj2'').1
            have hre := fr _ (List.getElem_mem hj1'') vv.val[j2] (List.getElem_mem hj2'')
              (by rw [h2v1]; exact hge1) (by rw [h2v1, h2v2])
            have hj12 : j1 = j2 := by
              have hsr := ((base _ (fun _ => ba1) (pf.1.mono g01)).1 faB.2.2.1).1
              have hreg_eq : stB.regs.val[j1].1 = stB.regs.val[j2].1 := by rw [← hr1, ← hr2, hre]
              by_contra hne_j
              rcases Nat.lt_or_gt_of_ne hne_j with hlt | hgt
              · exact absurd hreg_eq (by
                  intro h; have := (List.pairwise_iff_getElem.mp hsr) j1 j2 hj1' hj2' hlt
                  rw [h] at this; exact Nat.lt_irrefl _ this)
              · exact absurd hreg_eq (by
                  intro h; have := (List.pairwise_iff_getElem.mp hsr) j2 j1 hj2' hj1' hgt
                  rw [h] at this; exact Nat.lt_irrefl _ this)
            subst hj12
            rw [← h2B1, h2B2]
          have hkm := FinishBarrier.known_terms_mem_full hkt0 (w, tag, sz) hmem0
          have hik0 : certcheck_mach.is_known_term ar1 st w = ok true :=
            FinishBarrier.known_terms_is_known hkt0 (w, tag, sz) hmem0
          have hlf0 : (∃ a ep, ar1.nodes.val[w.val]? = some (.Load a ep)) ∨
              (∃ k, ar1.nodes.val[w.val]? = some (.Fresh k)) :=
            FinishBarrier.known_terms_is_load_or_fresh hkt0 (w, tag, sz) hmem0
          have hok_w : w ∈ st.terms.val ∨
              (certcheck_mach.is_known_term ar1 st w = ok true ∧
                ((∃ a ep, ar1.nodes.val[w.val]? = some (.Load a ep)) ∨
                  ∃ k, ar1.nodes.val[w.val]? = some (.Fresh k))) :=
            hkm.2.1.imp id fun _ => ⟨hik0, hlf0⟩
          have hw_lt1 : w.val < ar1.nodes.val.length := by
            rcases hkm.1 with ⟨e, he, rfl⟩ | ⟨cm', hcm', rfl⟩
            · exact lt_of_lt_of_le (ba.2.1 e.1.val e.2.val ⟨e, he, rfl, rfl⟩) pre1.length_le
            · exact lt_of_lt_of_le (coh.2.1 cm' hcm').2 pre1.length_le
          have hreg_st : RegHolds st stB.regs.val[j].1.val w.val := by
            have hregB_j : RegHolds stB stB.regs.val[j].1.val w.val :=
              ⟨stB.regs.val[j], List.getElem_mem hj1, rfl, by rw [he1]⟩
            rcases hro.2 (fun _ => ba1) faB.2.2.1 _ _ hregB_j with h | hge
            · exact h
            · omega
          obtain ⟨g, -, gReg, -⟩ := M.move
          have hmemM : (ep', w, t) ∈ Mv.val := by rw [hstA] at hmem; exact hmem
          have hw_lt0 : w.val < ar.nodes.val.length := by
            rcases hkm.1 with ⟨e, he, rfl⟩ | ⟨cm', hcm', rfl⟩
            · exact ba.2.1 e.1.val e.2.val ⟨e, he, rfl, rfl⟩
            · exact (coh.2.1 cm' hcm').2
          have hrep_w : ∃ x, LaneRepr (heapView X.arch X.prog σt) .Term (R.reg stB.regs.val[j].1.val) x ∧
              BeamcProofs.CertCheck.FactDefs.ObjFacts st w x := by
            obtain ⟨er, her, her1, her2⟩ := hreg_st
            obtain ⟨-, -, -, -, E0, ρ0, φ0, hc0, -, cv0, -, -, vw0, -, -, -, evn0, pn0, hP0⟩ := coh
            have held0 : ∀ b ∈ st.terms.val, ∃ x, FullRepr E0.view (ρ0 b.val) x ∧
                BeamcProofs.CertCheck.FactDefs.ObjFacts st b x := fun b hbt => by
              have hbtY : b ∈ y.2.1.terms.val := by rwa [← hterms]
              rcases hP0.2.known.1.2 b hbtY with ⟨u, hu, ty⟩ | ⟨_, wv, x, hnp, hlr, ho⟩
              · have hvl0 := BeamcProofs.CertCheck.PendFree.val_isValue (prefix_getElem? preY hu)
                have hlive : E0.live b.val :=
                  cv0 b.val (.inl (.inr (.inr (.inr (.inr ⟨b, hbt, rfl⟩))))) ar ⟨List.prefix_refl _, id⟩
                    fa.2.2.1 fa.2.2.2.1 fa.1 b.val .refl hvl0
                obtain ⟨t', x, hvn', hr'⟩ := hc0.pv.value b.val hlive hvl0
                have htEq : t' = .Term :=
                  BeamcProofs.CertCheck.BranchFactsOf.termLeaf_lane R gcG hA ht hr vo.1 lane hu ty (by
                    rwa [evn0] at hvn')
                subst htEq
                exact ⟨x, hr', nf.val b x hvl0 (by rwa [evn0] at hvn')⟩
              · have hpw : ρ0 b.val = wv := (pn0 b.val wv hnp).2
                exact ⟨x, by rw [hpw]; exact hlr, ho.keep (.of_eq (TagsWalk.step_facts ss.1).1)⟩
            by_cases hw_mem_T : w ∈ st.terms.val
            · obtain ⟨x, hr', ho'⟩ := held0 w hw_mem_T
              exact ⟨x, BeamcProofs.Sim.FullRepr.mono vw0
                (by rw [hc0.hm.regs _ _ ⟨er, her, her1, her2⟩]; exact hr'), ho'⟩
            · have ⟨hnt, hnz⟩ := hkm.2.1.resolve_left hw_mem_T
              have hobj0 : ∀ x, BeamcProofs.CertCheck.FactDefs.ObjFacts st w x := fun x =>
                ⟨fun e he hEq => absurd hEq (hnt e he), fun e he hEq => absurd hEq (hnz e he)⟩
              have hfield : certcheck_mach.is_field ar1 st w = ok true := by
                rcases (BeamcProofs.CertCheck.CmpOperands.known_cases hik0).2 with hwT | hf | hi | hl
                · exact absurd (by simpa [BeamcProofs.Ssa.deref_val] using hwT) hw_mem_T
                · exact hf
                · obtain ⟨_, hk, -⟩ := BeamcProofs.CertCheck.CmpOperands.imm_repr hi
                  rcases hlf0 with ⟨_, _, hnd⟩ | ⟨_, hnd⟩ <;> rw [hk] at hnd <;> cases hnd
                · unfold certcheck_mach.is_literal at hl
                  obtain ⟨n, hn, hb⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hl
                  have hk := BeamcProofs.CertCheck.ArenaOk.get_ok hn
                  cases n with
                  | Literal _ =>
                    rcases hlf0 with ⟨_, _, hnd⟩ | ⟨_, hnd⟩ <;> rw [hk] at hnd <;> cases hnd
                  | _ => simp at hb
              obtain ⟨m0, hm0, hw0⟩ := hP0.2.view
              rw [hP0.2.epoch, hep] at hm0
              have hfield0 : ∃ a b k, ar.nodes.val[w.val]? = some (.Load a st.epoch) ∧
                  certcheck_mach.base_off ar a = ok (b, k) ∧ k ≠ (-2)#i64 ∧
                  BeamcProofs.CertCheck.Region.TermWord b k 8#u8 st := by
                obtain ⟨a, b, k, hload1, hbo1, hne, htw⟩ := BeamcProofs.CertCheck.NameField.isField_cases hfield
                have hload0 : ar.nodes.val[w.val]? = some (.Load a st.epoch) := by
                  have := prefix_getElem? pre1 (List.getElem?_eq_getElem hw_lt0)
                  rw [hload1] at this; exact (List.getElem?_eq_getElem hw_lt0).trans this.symm
                have hbo0 : certcheck_mach.base_off ar a = ok (b, k) := by
                  have hlt_a : a.val < ar.nodes.val.length := by
                    have hwl : (wArena ar)[w.val]? = some (.Load a st.epoch) :=
                      BeamcProofs.CertCheck.Rebuild.w_plain hload0 (by simp [decodeLeaf])
                    have h := fa.1 w.val _ hwl
                    exact lt_trans (by change a.val < w.val at h; exact h) hw_lt0
                  have ha_eq := prefix_getElem? pre1 (List.getElem?_eq_getElem hlt_a)
                  have get_of_ge : ∀ {x : U32} {nx}, ar.nodes.val[x.val]? = some nx →
                      ssa_sym.sym.Arena.get ar x = ok nx := fun {x nx} hx => by
                    unfold ssa_sym.sym.Arena.get
                    have hlt_x := (List.getElem?_eq_some_iff.mp hx).1
                    have hxv := (List.getElem?_eq_some_iff.mp hx).2
                    have hcast : (lift (UScalar.cast .Usize x) : Result Usize) = ok (UScalar.cast .Usize x) := rfl
                    simp only [hcast, bind_ok]
                    have hval : (UScalar.cast .Usize x).val = x.val :=
                      UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by scalar_tac)
                    change ar.nodes.index_usize (UScalar.cast .Usize x) = ok nx
                    simp [alloc.vec.Vec.index_usize, hval, hlt_x, hxv]
                  unfold certcheck_mach.base_off at hbo1 ⊢
                  obtain ⟨na, hna1, hrest⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hbo1
                  have hna1' := BeamcProofs.CertCheck.ArenaOk.get_ok hna1
                  have hna0' : ar.nodes.val[a.val]? = some na := by
                    rw [ha_eq] at hna1'; exact (List.getElem?_eq_getElem hlt_a).trans hna1'
                  rw [get_of_ge hna0', bind_ok]
                  cases na with
                  | Add x y =>
                    dsimp only at hrest ⊢
                    have hlt_y : y.val < ar.nodes.val.length := by
                      have hwl : (wArena ar)[a.val]? = some (.Add x y) :=
                        BeamcProofs.CertCheck.Rebuild.w_plain hna0' (by simp [decodeLeaf])
                      have h := (fa.1 a.val _ hwl).2
                      exact lt_trans (by change y.val < a.val at h; exact h) hlt_a
                    obtain ⟨ny, hny1, hrest⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hrest
                    have hny0' : ar.nodes.val[y.val]? = some ny := by
                      have hy := prefix_getElem? pre1 (List.getElem?_eq_getElem hlt_y)
                      have := BeamcProofs.CertCheck.ArenaOk.get_ok hny1
                      rw [hy] at this; exact (List.getElem?_eq_getElem hlt_y).trans this
                    rw [get_of_ge hny0', bind_ok]
                    exact hrest
                  | Sub x y =>
                    dsimp only at hrest ⊢
                    have hlt_y : y.val < ar.nodes.val.length := by
                      have hwl : (wArena ar)[a.val]? = some (.Sub x y) :=
                        BeamcProofs.CertCheck.Rebuild.w_plain hna0' (by simp [decodeLeaf])
                      have h := (fa.1 a.val _ hwl).2
                      exact lt_trans (by change y.val < a.val at h; exact h) hlt_a
                    obtain ⟨ny, hny1, hrest⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hrest
                    have hny0' : ar.nodes.val[y.val]? = some ny := by
                      have hy := prefix_getElem? pre1 (List.getElem?_eq_getElem hlt_y)
                      have := BeamcProofs.CertCheck.ArenaOk.get_ok hny1
                      rw [hy] at this; exact (List.getElem?_eq_getElem hlt_y).trans this
                    rw [get_of_ge hny0', bind_ok]
                    exact hrest
                  | _ => exact hrest
                exact ⟨a, b, k, hload0, hbo0, hne, htw⟩
              obtain ⟨a, b, k, hload0, hbo0, hne, htw⟩ := hfield0
              obtain ⟨vb, hrb, hob⟩ := held0 b (by simpa [BeamcProofs.Ssa.deref_val] using BeamcProofs.CertCheck.Region.contains_mem htw.1)
              have low0 : ∀ a y, E0.view.stable a = some y → a < 2 ^ 64 := fun a y hy => by
                have h1 := hw0 a y hy
                unfold BeamcProofs.Sim.Memory.words at h1
                split at h1
                · rename_i al; exact al.2
                · cases h1
              obtain ⟨yw, x, hyw, hr'⟩ := BeamcProofs.CertCheck.FieldVal.field_word low0 hrb hob htw hne
              have hw_m := hw0 _ _ hyw
              unfold BeamcProofs.Sim.Memory.words at hw_m
              split at hw_m
              swap
              · cases hw_m
              have wl0 : (wArena ar)[w.val]? = some (.Load a st.epoch) := by
                simpa [ofExtracted] using BeamcProofs.CertCheck.Rebuild.w_plain hload0 (by simp [decodeLeaf])
              have el0 : ρ0 w.val = m0.read64 (ρ0 a.val) := hc0.pv.load _ _ _ m0 wl0 hm0
              have ea0 : ρ0 a.val = ρ0 b.val + k.bv :=
                BeamcProofs.CertCheck.MemReadSem.base_off_sound (BeamcProofs.CertCheck.FieldVal.addrVal hc0.pv) hbo0
              have ey0 : yw.toNat = (m0.read64 (ρ0 a.val)).toNat := by
                rw [← Option.some.inj hw_m, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (BitVec.isLt _), BitVec.ofNat_toNat,
                  BitVec.setWidth_eq, ea0]
              have hr_w : FullRepr E0.view (ρ0 w.val) x := by
                rw [el0, ← BitVec.setWidth_eq (m0.read64 (ρ0 a.val)), ← BitVec.ofNat_toNat, ← ey0]
                exact hr'
              exact ⟨x, BeamcProofs.Sim.FullRepr.mono vw0
                (by rw [hc0.hm.regs _ _ ⟨er, her, her1, her2⟩]; exact hr_w), hobj0 x⟩
          have hobj_t : ∀ x, BeamcProofs.CertCheck.FactDefs.ObjFacts st w x →
              BeamcProofs.CertCheck.FactDefs.ObjFacts stB0 t x := by
            intro x ho
            obtain ⟨htg, hsz⟩ := ho
            have hstB0_G : stB0.tags = G :=
              (by rw [hcs0]; dsimp only; exact (barrier_base run out0 ⟨op', imm', args', ro, es ▸ hk, hcol'⟩).2.2.2.2.2.2.1.trans (by rw [hstA]))
            have hstB0_Z : stB0.sizes = Z :=
              (by rw [hcs0]; dsimp only; exact (barrier_base run out0 ⟨op', imm', args', ro, es ▸ hk, hcol'⟩).2.2.2.2.2.2.2.1.trans (by rw [hstA]))
            refine ⟨?_, ?_⟩
            · intro et htt hteq
              rw [hstB0_G] at htt
              rcases hG et htt with ⟨ht_old, -⟩ | ⟨ep1, w1, sz1, hep1, hm1, ⟨kn1, hkt1, hmem1⟩, hne1⟩
              · have hlt := nf.tagsIn et (by rw [← (TagsWalk.step_facts stepB).1.1]; exact ht_old)
                have := pre1.length_le; have := gB.1.length_le; rw [hteq] at hlt; omega
              · have ew : w1 = w := moved_uniq' hteq hep1 hep' hm1 (by rwa [hteq])
                subst ew
                have hkm1 := FinishBarrier.known_terms_mem_full hkt1 (w1, et.2, sz1) hmem1
                rcases BeamcProofs.CertCheck.HeapZoneOf.fact_of_entry hkm1.2.2.1 with hmax | ⟨e, he, h1, h2⟩
                · exact absurd hmax hne1
                · have := htg e (by simpa [BeamcProofs.Ssa.deref_val] using he) h1
                  rwa [h2] at this
            · intro ez hsz_t hzeq
              rw [hstB0_Z] at hsz_t
              rcases hZ ez hsz_t with ⟨hz_old, -⟩ | ⟨ep1, w1, tag1, hep1, hm1, ⟨kn1, hkt1, hmem1⟩, hgt1⟩
              · have hlt := nf.sizesIn ez (by rw [← (TagsWalk.step_facts stepB).1.2]; exact hz_old)
                have := pre1.length_le; have := gB.1.length_le; rw [hzeq] at hlt; omega
              · have ew : w1 = w := moved_uniq' hzeq hep1 hep' hm1 (by rwa [hzeq])
                subst ew
                have hkm1 := FinishBarrier.known_terms_mem_full hkt1 (w1, tag1, ez.2) hmem1
                rcases BeamcProofs.CertCheck.HeapZoneOf.size_of_entry hkm1.2.2.2 with h1 | ⟨e, he, h1, h2⟩
                · rw [h1] at hgt1; exact absurd hgt1 (by decide)
                · obtain ⟨es', hes', hlen'⟩ := hsz e (by simpa [BeamcProofs.Ssa.deref_val] using he) h1
                  exact ⟨es', hes', by rw [← h2]; exact hlen'⟩
          obtain ⟨x, hrep_x, hobj_w⟩ := hrep_w
          have hrep_g := (gReg stB.regs.val[j].1 hroot).2 x hrep_x
          have hnp_t : ¬ Pend ps' t.val := by
            intro hp
            obtain ⟨e, he, -, u, hu, hux⟩ := hp.of_push hrb hbs
            rcases rv e he u hu with ⟨k, hk⟩ | ⟨k, hk⟩ <;>
              (rw [hux] at hk
               have := (List.getElem?_eq_some_iff.mp hk).1
               have := pre1.length_le; have := gB.1.length_le
               omega)
          have hmv_eq_g : ∀ (r_c : U32), certcheck_mach.loc_in (alloc.vec.Vec.deref ro) (.Reg r_c) = ok true →
              RegHolds st r_c.val w.val → R'.reg r_c.val = R'.reg stB.regs.val[j].1.val := by
            intro r_c hrc_root hrc_st
            obtain ⟨-, -, -, -, E0, ρ0, φ0, hc0, -⟩ := coh
            have hR_eq : R.reg r_c.val = R.reg stB.regs.val[j].1.val := by
              rw [hc0.hm.regs _ _ hrc_st, hc0.hm.regs _ _ hreg_st]
            rw [(gReg r_c hrc_root).1 (.inr ⟨x, by rw [hR_eq]; exact hrep_x⟩),
                (gReg stB.regs.val[j].1 hroot).1 (.inr ⟨x, hrep_x⟩), hR_eq]
          refine ⟨_, x, ?_, hrep_g,
            ⟨fun e he h1 => (hobj_t x hobj_w).1 e (by rw [hcs0]; exact he) h1,
             fun e he h1 => (hobj_t x hobj_w).2 e (by rw [hcs0]; exact he) h1⟩⟩
          unfold barPin
          rw [ite_eq_right hnp_t]
          by_cases hexR : ∃ r', RegHolds stB0 r' t.val
          · have hexR2 : ∃ r', RegHolds st2 r' t.val := by simpa [RegHolds, hst2_fields.1] using hexR
            rw [dif_pos hexR2]
            congr 1
            have hr' := Classical.choose_spec hexR2
            obtain ⟨-, -, ⟨Tnk, -, hTnk, hne⟩, -, wi, ⟨v1, -, est'⟩, hwsLen, hws, -⟩ := run
            rw [hTnk op' imm' args' ro (es ▸ hk) hcol'] at hne
            obtain ⟨ie, ve, -, -, est2⟩ := FinishBarrier.new_epoch_eq hne
            have hr3 : RegHolds st3 (Classical.choose hexR2) t.val := by
              obtain ⟨e', he', he1', he2'⟩ := hr'
              exact ⟨e', by rw [show st3.regs = st2.regs from by rw [hst2_fields.1, ← stAsp, hcs0]; dsimp only; rw [est']]; exact he', he1', he2'⟩
            rcases wi.2.2.2.2 _ _ hr3 with ⟨hrA, -⟩ | ⟨j', hj', hlj, hwr, hval⟩
            · obtain ⟨e', he', he1', he2'⟩ := hrA
              have heV : e' ∈ vv.val := by rw [est2, hstA] at he'; exact he'
              obtain ⟨j2, hlj2, hje2⟩ := List.mem_iff_getElem.mp heV
              have hlj2' : j2 < stB.regs.val.length := by rw [← hlen]; exact hlj2
              have he2_t : vv.val[j2].2 = t := by rw [hje2]; exact UScalar.eq_of_val_eq he2'
              have belowB : ∀ e0 ∈ stB.regs.val, e0.2.val < arB.nodes.val.length :=
                fun e0 he0 => (base _ (fun _ => ba1) (pf.1.mono g01)).1 faB.2.2.1 |>.2.1 _ _ ⟨e0, he0, rfl, rfl⟩
              have noL2 : arL2.overflow = false := by
                cases hh : arL2.overflow
                · rfl
                · exact absurd (faA.2.2.1.symm.trans (fgL2.2.1 hh)) (by decide)
              have fr := BeamcProofs.CertCheck.ApplyGc.loop2_fresh belowB hl2_eq noL2
              have hre : vv.val[j2].1 = vv.val[j].1 :=
                fr _ (List.getElem_mem hlj2) vv.val[j] (List.getElem_mem hj2) (by rw [he2_t]; exact hmv_ge)
                  (by rw [he2_t, he2])
              have hr1 : vv.val[j].1 = stB.regs.val[j].1 := (hregOK j hj1 hj2).1
              have he1_r : (Classical.choose hexR2) = vv.val[j2].1.val := by rw [← he1', hje2]
              exact by rw [he1_r, hre, hr1]
            · rcases hval with ⟨hne, heq⟩ | ⟨-, hge⟩
              · have hmem_r : ws.val[j'].val ∈ (alloc.vec.Vec.deref res).val := (hws j' hlj (by omega)).2.2 hne
                have hlt_r : ws.val[j'].val.val < ar1.nodes.val.length := by
                  rcases resNodes _ hmem_r with ⟨k, hk⟩ | ⟨k, hk⟩
                  · exact (List.getElem?_eq_some_iff.mp hk).1
                  · exact (List.getElem?_eq_some_iff.mp hk).1
                have := gB.1.length_le
                omega
              · rcases hge with hge | hovf
                · have hltA : t.val < arA.nodes.val.length := (List.getElem?_eq_some_iff.mp hkfA).1
                  omega
                · rw [faB0.2.2.1] at hovf; cases hovf
          · have hnoR2 : ¬ ∃ r', RegHolds st2 r' t.val := by simpa [RegHolds, hst2_fields.1] using hexR
            rw [dif_neg hnoR2]
            have hno_slot : ¬ ((∃ k, arB0.nodes.val[t.val]? = some (.Fresh k)) ∧
                (∃ ep' w0 b, b.val = t.val ∧ ep'.val = st.epoch.val + 1 ∧ (ep', w0, b) ∈ stB0.moved.val) ∧
                ∃ e ∈ stB0.mem.val, e.2.1 = 8#u8 ∧ e.2.2.val = t.val ∧
                  BeamcProofs.CertCheck.HomesSp.SpTerm (wArena arB0) e.1.val) := by
              rintro ⟨-, -, e, he, -, he2, hsp_e⟩
              have hm_c : e ∈ cc.val := by
                rw [hstB0_mem] at he
                rcases List.mem_append.mp he with hc | hmw
                · exact hc
                · exfalso
                  obtain ⟨-, ha, -⟩ := run.2.2.2.2.2.2.2.2.2.2.2.vals _ hmw
                  unfold certcheck_mach.ctx_x_reg_addr at ha
                  obtain ⟨⟨b', k⟩, hbo', ha⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp ha
                  obtain ⟨n', hn', ha⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp ha
                  have hgn' : ar1.nodes.val[b'.val]? = some .Ctx := by
                    cases n' <;> simp at ha
                    exact BeamcProofs.CertCheck.MemReadSem.get_ok hn'
                  have hgnB0 : (wArena arB0)[b'.val]? = some .Ctx := by
                    have h1 := prefix_getElem? (gB.1.trans (gBA.1.trans gA2.1)) hgn'
                    exact BeamcProofs.CertCheck.Rebuild.w_plain h1 (by simp [decodeLeaf])
                  have hreach : Reaches (wArena arB0) e.1.val b'.val := by
                    have hboB0 := BeamcProofs.CertCheck.Coh.base_off_prefix' (gB.1.trans (gBA.1.trans gA2.1)) hbo'
                    exact base_off_reaches hboB0
                  obtain ⟨w', hw', hspw⟩ := hsp_e b'.val hreach
                  rw [hgnB0] at hw'; cases hw'; simp [BeamcProofs.CertCheck.HomesSp.SpAddrNode] at hspw
              exact hnc_t ⟨e, hm_c, he2.symm ▸ hmv_ge, he2⟩
            have hex_mv : ∃ r : U32,
                certcheck_mach.loc_in (alloc.vec.Vec.deref ro) (.Reg r) = ok true ∧
                (∃ k, arB0.nodes.val[t.val]? = some (.Fresh k)) ∧
                (¬ ∃ e ∈ stB0.regs.val, e.2.val = t.val) ∧
                (∃ ep' w0 b, b.val = t.val ∧ ep'.val = st.epoch.val + 1 ∧ (ep', w0, b) ∈ stB0.moved.val ∧
                  (w0 ∈ st.terms.val ∨
                    (certcheck_mach.is_known_term ar1 st w0 = ok true ∧
                      ((∃ a ep, ar1.nodes.val[w0.val]? = some (.Load a ep)) ∨
                        ∃ k, ar1.nodes.val[w0.val]? = some (.Fresh k)))) ∧
                  RegHolds st r.val w0.val) :=
              ⟨stB.regs.val[j].1, hroot, ⟨kf, hkf2⟩,
                fun ⟨e, he, hev⟩ => hexR ⟨e.1.val, e, he, rfl, hev⟩,
                ep', w, t, rfl, by rw [← hstB_ep]; exact hep', by rw [hstB0_moved]; exact hmemM, hok_w, hreg_st⟩
            dsimp only [mv]
            rw [dif_neg hno_slot, dif_pos hex_mv]
            congr 1
            obtain ⟨hrc_root, -, -, ep1, w1, b1, hb1, hep1, hm1, -, hrc_st⟩ := Classical.choose_spec hex_mv
            have hb1_eq : b1 = t := UScalar.eq_of_val_eq hb1
            have ew1 : w1 = w := moved_uniq' rfl (by rw [hstB_ep]; exact hep1) hep'
              (by rw [hstB0_moved] at hm1; rwa [hb1_eq] at hm1) hmemM
            subst ew1
            have hnp_none : (npin t.val).isSome = false := by
              obtain ⟨-, -, -, -, _, _, _, -, -, -, -, -, -, -, -, -, -, pn0, -⟩ := coh
              cases hnp : npin t.val with
              | none => rfl
              | some wv =>
                have hlt := (pn0 t.val wv hnp).1
                have := preB.length_le
                dsimp only at hlt
                omega
            rw [ite_eq_right hnp_t, if_neg (by simp [hnp_none])]
            exact congrArg some (hmv_eq_g (Classical.choose hex_mv) hrc_root hrc_st))
      exact ⟨hvf.1, fun t ht =>
        (hvf.2 t (by exact ht)).imp
          (fun ⟨u, hu, ty⟩ => ⟨u, prefix_getElem? hpreB2 hu, ty⟩)
          (fun ⟨hwn, w, x, hnp, hlr, ho⟩ =>
            ⟨hwn.mono hpreB2, w, x, hnp, hlr,
              ⟨fun e he h1 => ho.1 e (by exact he) h1,
               fun e he h1 => ho.2 e (by exact he) h1⟩⟩)⟩

    have tab : HomesTab X.abi.csr_slots.val (arB, stB) :=
      BeamcProofs.CertCheck.CsrHomesAt.homesTab_step stepB
        ((BeamcProofs.CertCheck.CsrHomesAt.homesTab_step ss.1
          (BeamcProofs.CertCheck.CsrHomesWalk.homesTab_tgtAt R gcG ht (.inl hr))).keep rfl g01)
    have held : CsrHomesHeld BeamcProofs.Sim.MachEv.Arch.x86 arB stB true := by
      have hg := run.2.1
      rw [es, hk] at hg
      exact BeamcProofs.CertCheck.CsrHomesOk.csrHomesHeld_barrier hg
        hcol' out run.2.2.2.2.2.2.2.2.2.1
    have pn := coh
    obtain ⟨-, -, -, -, E0, ρ0, φ0, -, -, -, -, -, -, -, -, -, -, pn, -⟩ := pn
    have M' : BarMach X σt σt' R R' eC' (CutEnvV X eC pin ma Zn npin y psT) (alloc.vec.Vec.deref ro) stp' ar st st2
        Zn Zn' := by rw [es]; exact M
    have nfB : NodeFacts arB stB (excVn psT ps' npin vn) :=
      nfE.keep (.of_eq (TagsWalk.step_facts stepB).1) preB
    exact BeamcProofs.CertCheck.GcMachBarrier.gcMach_of_barrier (csrW := eC')
      (pin := fun x => (fz x).or (npin x)) (mv := mv) run out s8
      (BeamcProofs.CertCheck.HomesSp.homesStable_of_inv homB faB.2.2.1) slotTree
      (by rw [← show st2.epoch = st1.epoch by rw [hst2_fields.2.2.2.1, ← stAsp, hcs0]]; exact lk)
      (BeamcProofs.CertCheck.BarTermRoots.termRoots_of_lane laneA)
      (fun E ρ φ _ _ evn j w hw hu htn => by
        obtain ⟨-, x, hx⟩ := htn
        rw [evn] at hx
        exact unbE j w hw hu x hx)
      (bar_mem_noVal run out (BeamcProofs.CertCheck.HomesSp.homesSp_of_inv homB faB.2.2.1)
        ⟨op', imm', args', ro, es ▸ hk, hcol'⟩)
      (by rw [← show st2.epoch = st1.epoch by rw [hst2_fields.2.2.2.1, ← stAsp, hcs0]]
          exact ⟨memOpen.1.trans (congrArg some memR.symm), memOpen.2⟩) resNodes termsRes (fun E ρ φ _ t htm htn => resV t (dm htm) htn.1)
      (BeamcProofs.CertCheck.BarResNew.resOne_of run out faB0.2.2.1 faB (fun t htm h => (resV t (dm htm) h).1) nd)
      (fun E hE p y hm hr k hkB => by
        rw [ctxE E hE]
        by_cases hmg : ∃ (flag flagReg : U32),
            MapGetFlag ar st psT step psT.lits npin flag ∧
            (∀ bar, ps'.bars.val[psT.bars.val.length]? = some bar →
              ∀ y ∈ bar.results.val, (∃ k, ar.nodes.val[y.val]? = some (.Val k)) ∨ y = flag) ∧
            (∀ p, Has (wArena ar2) st2 p flag.val → p = .reg flagReg.val) ∧
            (∀ bar, ps'.bars.val[psT.bars.val.length]? = some bar →
              bar.op = certcheck_mach.path_check.B_PRIM ∧ bar.imm.val[0]? = some 11#u64) ∧
            RegHolds st2 flagReg flag.val
        · let flag := hmg.choose
          let flagReg := hmg.choose_spec.choose
          obtain ⟨mgf, resSub, onlyFlag, -, -⟩ := hmg.choose_spec.choose_spec
          have hy' : y ∈ res.val := dm hm
          rcases resSub _ hbar y hy' with ⟨kv, hkv⟩ | rfl
          · exfalso
            have hB := BeamcProofs.CertCheck.SegStep.wArena_plain
              (prefix_getElem? (pre1.trans gB.1) hkv) (by simp [decodeLeaf])
            rw [hkB] at hB; cases hB
          · have hhas : Has (wArena ar2) st2 = Has (wArena ar2) st1 := by
              funext q z; unfold Has RegHolds; simp only [hst2_fields.1, hst2_fields.2.1, ← stAsp, hcs0]; cases q <;> trivial
            have hrp2 : Has (wArena ar2) st2 p flag.val := by
              rw [hhas]; exact hr.mono (wArena_prefix gB2.1)
            have ep : p = .reg flagReg.val := onlyFlag p hrp2
            subst ep
            simp only [fz, dite_eq_left hmg, ↓reduceIte, Option.some_or]
            rfl
        · have efz : fz = fz0 := by simp [fz, dif_neg hmg]
          rw [efz]
          have noF0 : ∀ e ∈ psT.bar_res.val, e.1 = step → ∀ t ∈ e.2.val, ∀ j,
              ar.nodes.val[t.val]? ≠ some (.Fresh j) := noF.resolve_right hmg
          have valsVal' : ∀ t ∈ vals.val, ∃ k, ar.nodes.val[t.val]? = some (.Val k) := by
            intro t ht
            rcases valsVal t ht with hV | ⟨j, hj⟩
            · exact hV
            · rcases bp.1 with h0 | ⟨e, he, hes, rfl⟩
              · rw [h0] at ht; cases ht
              · exact absurd hj (noF0 e he hes t ht j)
          have hcomm : (fz0 y.val).or (npin y.val) = (npin y.val).or (fz0 y.val) := by
            cases h0 : fz0 y.val with
            | none => simp
            | some w0 =>
              have hge := (fzNew_of ar ar1 ar2 st2 pin.ctx R' _ _ h0).1
              cases hp0 : npin y.val with
              | none => simp
              | some wp =>
                obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, pn0, -⟩ := coh
                exact absurd (pn0 y.val wp hp0).1 (Nat.not_lt.mpr hge)
          rw [hcomm]
          have hhas : Has (wArena ar2) st2 = Has (wArena ar2) st1 := by
            funext q z; unfold Has RegHolds; simp only [hst2_fields.1, hst2_fields.2.1, ← stAsp, hcs0]; cases q <;> trivial
          have efz0 : fzOf ar ar1 ar2 st2 pin.ctx R' = fzOf ar ar1 ar2 st1 pin.ctx R' := by
            funext x; unfold BeamcProofs.CertCheck.BarResPin.fzOf; rw [hhas]
          rw [show fz0 = fzOf ar ar1 ar2 st2 pin.ctx R' from rfl, efz0]
          have hhas_eq : ∀ q z, Has (wArena ar2) st1 q z ↔ Has (wArena arB0) st1 q z := by
            intro q z
            have hget : ∀ i, i < arB0.nodes.val.length → (wArena ar2)[i]? = (wArena arB0)[i]? := fun i hi => by
              obtain ⟨tl, htl⟩ := hpreB2
              simp only [wArena, ← htl, List.map_append]
              exact List.getElem?_append_left (by simpa [List.length_map] using hi)
            have hmem_lt : ∀ e ∈ st1.mem.val, e.1.val < arB0.nodes.val.length := by
              intro e he
              have hm1 := (barrier_base run out ⟨op', imm', args', ro, es ▸ hk, hcol'⟩).2.2.2.2.1
              rw [hm1] at he
              rcases List.mem_append.mp he with hc | hmw
              · have ia1 : BeamcProofs.CertCheck.Walk.InArena (ar1, st) := by
                  obtain ⟨⟨srt, rb, fb⟩, bm, rr, tb⟩ := BeamcProofs.CertCheck.InArenaWalk.inArena_tgtAt R gcG ht (.inl hr) fa
                  exact ⟨⟨srt, fun r x hx => lt_of_lt_of_le (rb r x hx) g01.1.length_le,
                    fb.imp id fun hf => lt_of_lt_of_le hf g01.1.length_le⟩,
                    BeamcProofs.CertCheck.Walk.belowM_mono g01.1 bm,
                    BeamcProofs.CertCheck.Walk.regionBelow_mono g01.1 tb⟩
                have hom1 : BeamcProofs.CertCheck.Walk.HomesInv ar (ar1, st) := by
                  exact BeamcProofs.CertCheck.Walk.homesInv_mono g01.1 hom
                have bA := BeamcProofs.CertCheck.BarrierInArena.bnd_barrier R run.2.1 ia1 hom1 faA.2.2.1 hMv
                exact lt_of_lt_of_le (bA.mem e hc).1 gA2.1.length_le
              · obtain ⟨-, ha, -⟩ := run.2.2.2.2.2.2.2.2.2.2.2.vals _ hmw
                rcases BeamcProofs.CertCheck.BarPlace.ctxOff_of
                    (BeamcProofs.CertCheck.FinishBarrierRun.ctxXNode_of ha) with
                  ⟨_, ⟨hx, -⟩ | ⟨_, _, _, _, _, ⟨hx, -⟩ | ⟨hx, -⟩⟩⟩ <;>
                  exact lt_of_lt_of_le
                    (by simpa [wArena] using (List.getElem?_eq_some_iff.mp hx).1)
                    (gB.1.trans (gBA.1.trans gA2.1)).length_le
            cases q with
            | reg r => rfl
            | ctx off =>
              constructor
              · rintro ⟨e, he, hc, hze⟩
                refine ⟨e, he, ?_, hze⟩
                have hlt := hmem_lt e he
                rcases hc with ⟨hx, hoff⟩ | ⟨b0, k0, c0, hb0, hk0, hadd | hsub⟩
                · exact .inl ⟨by rwa [hget e.1.val hlt] at hx, hoff⟩
                · have hx : (wArena arB0)[e.1.val]? = some (.Add b0 k0) := by
                    have h1 := hadd.1; rwa [hget e.1.val hlt] at h1
                  obtain ⟨hblt, hklt⟩ := faB0.1 e.1.val _ hx
                  exact .inr ⟨b0, k0, c0,
                    by rwa [hget b0.val (lt_trans hblt hlt)] at hb0,
                    by rwa [hget k0.val (lt_trans hklt hlt)] at hk0,
                    .inl ⟨hx, hadd.2⟩⟩
                · have hx : (wArena arB0)[e.1.val]? = some (.Sub b0 k0) := by
                    have h1 := hsub.1; rwa [hget e.1.val hlt] at h1
                  obtain ⟨hblt, hklt⟩ := faB0.1 e.1.val _ hx
                  exact .inr ⟨b0, k0, c0,
                    by rwa [hget b0.val (lt_trans hblt hlt)] at hb0,
                    by rwa [hget k0.val (lt_trans hklt hlt)] at hk0,
                    .inr ⟨hx, hsub.2⟩⟩
              · exact Has.mono (wArena_prefix hpreB2)
          have efz_ar : fzOf ar ar1 ar2 st1 pin.ctx R' = fzOf ar ar1 arB0 st1 pin.ctx R' := by
            funext x; unfold BeamcProofs.CertCheck.BarResPin.fzOf
            simp only [hhas_eq]
          rw [efz_ar]
          exact BeamcProofs.CertCheck.BarResPin.resFresh_of R R' pin.ctx run out hl valsVal' ba faB0.2.2.1 fa1.2.2.2.1
              fa1.2.2.1 gB pn p y hm hr k hkB)
      (fun E hE p y hm hr k hkB _ => by
        rw [ctxE E hE]
        have hfz_eq : fz y.val = fz0 y.val := by
          by_cases hmg : ∃ (flag flagReg : U32),
              MapGetFlag ar st psT step psT.lits npin flag ∧
              (∀ bar, ps'.bars.val[psT.bars.val.length]? = some bar →
                ∀ y ∈ bar.results.val, (∃ k, ar.nodes.val[y.val]? = some (.Val k)) ∨ y = flag) ∧
              (∀ p, Has (wArena ar2) st2 p flag.val → p = .reg flagReg.val) ∧
              (∀ bar, ps'.bars.val[psT.bars.val.length]? = some bar →
                bar.op = certcheck_mach.path_check.B_PRIM ∧ bar.imm.val[0]? = some 11#u64) ∧
              RegHolds st2 flagReg flag.val
          · let flag := hmg.choose
            obtain ⟨mgf, -, -, -, -⟩ := hmg.choose_spec.choose_spec
            have hne : y.val ≠ flag.val := by
              intro heq; rw [heq] at hkB
              obtain ⟨kf, hkf⟩ := mgf.1
              have hB := prefix_getElem? (wArena_prefix (pre1.trans gB.1)) hkf
              rw [hkB] at hB; cases hB
            have efz : fz = fun z => if z = flag.val then some (R'.reg hmg.choose_spec.choose.val) else fz0 z := by
              dsimp only [fz]
              rw [dite_eq_left hmg]
            rw [efz]
            exact ite_eq_right hne
          · have efz : fz = fz0 := by
              dsimp only [fz]
              rw [dite_eq_right hmg]
            rw [efz]
        rw [hfz_eq]
        have hcomm : (fz0 y.val).or (npin y.val) = (npin y.val).or (fz0 y.val) := by
          cases h0 : fz0 y.val with
          | none => simp
          | some w0 =>
            have hge := (fzNew_of ar ar1 ar2 st2 pin.ctx R' _ _ h0).1
            cases hp0 : npin y.val with
            | none => simp
            | some wp =>
              obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, pn0, -⟩ := coh
              exact absurd (pn0 y.val wp hp0).1 (Nat.not_lt.mpr hge)
        rw [hcomm]
        exact BarResPin.resPin_of (fz := fz0) bp.1 l1 once fa1.2.2.1 gB (preY.trans preB) vo.2.1
          (fun p x n w hrx hpx hvx hw => by
            have hrx2 : Has (wArena arB) st2 p x := by
              cases p <;> (unfold Has RegHolds at hrx ⊢; simp only [hst2_fields.1, hst2_fields.2.1, ← stAsp, hcs0]; exact hrx)
            rw [cxE p (retOf p x hrx2 hpx ⟨hvx.choose, prefix_getElem? preY hvx.choose_spec.1⟩), ← hRR]
            exact BeamcProofs.CertCheck.RetWord.pwRet_place hpc hsg ht hi hte fa2 uq2 ba pf pf2 p x n w (up2 hrx2) hpx
              (hvx.mono preY) hw) p y hm hr k hkB)
      (BeamcProofs.CertCheck.BarrierSorted.termsHeld_of R hfin c1 resNodes bp.2.2.1 gB.1)
      ⟨op', imm', args', ro, es ▸ hk, hcol'⟩
      hMvB nfB.tagsIn nfB.sizesIn nf.sizesPos
      (fun w hwt hregB E ρ φ hcB hE evn _ cvB hpinB => by
        have hwtY : w ∈ y.2.1.terms.val := by rwa [← hterms]
        rcases hE.2.known.1.2 w hwtY with ⟨u, hu, ty⟩ | ⟨_, wv, x, hnp, hlr, ho⟩
        · have hvl := BeamcProofs.CertCheck.PendFree.val_isValue (prefix_getElem? (preY.trans preB) hu)
          have hvl0 := BeamcProofs.CertCheck.PendFree.val_isValue (prefix_getElem? preY hu)
          obtain ⟨eB, heB, rfl⟩ := hregB
          have hsn : BeamcProofs.CertCheck.Live.StateNode stB eB.2.val := .inl ⟨eB, heB, rfl⟩
          have hlive : E.live eB.2.val :=
            cvB eB.2.val (.inl (.inl ⟨eB, heB, rfl⟩)) arB ⟨List.prefix_refl _, id⟩ faB.2.2.1 faB.2.2.2.1 faB.1 eB.2.val .refl hvl
          obtain ⟨t', x, hvn', hr'⟩ := hcB.pv.value eB.2.val hlive hvl
          have hvnE := hvn'
          rw [evn] at hvnE
          have hnp : ¬ Pend psT eB.2.val :=
            pf.1 eB.2.val (.inl (.inr (.inr (.inr (.inr ⟨eB.2, hwt, rfl⟩))))) ar ⟨List.prefix_refl _, id⟩
              fa.2.2.1 fa.2.2.2.1 fa.1 eB.2.val .refl hvl0
          rw [excVn_keep hnp] at hvnE
          have htEq : t' = .Term :=
            BeamcProofs.CertCheck.BranchFactsOf.termLeaf_lane R gcG hA ht hr vo.1 lane hu ty hvnE
          subst htEq
          exact ⟨x, hr', nf.val eB.2 x hvl0 hvnE⟩
        · have hlt_w : w.val < ar.nodes.val.length := by
            obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, pn_coh, -⟩ := coh
            exact (pn_coh w.val wv hnp).1
          have hsn_w : BeamcProofs.CertCheck.Live.StateNode st w.val :=
            .inr (.inr (.inr (.inr ⟨w, hwt, rfl⟩)))
          have hpw : ρ w.val = wv := (hpinB w.val wv (by simp [hfz_none_of_state w.val hlt_w hsn_w, hnp])).2
          rw [hpw]
          exact ⟨x, hlr, ho.keep (.of_eq (TagsWalk.step_facts ss.1).1)⟩)
      (barSite_of hte hcol bp run ⟨cs, hcs0⟩ out hsv (g01.1.trans (gB.1.trans (gBA.1.trans gA2.1))) preB faA faB
        faB0.2.2.1 s8 slotTree unbE valsVal (fun t ht => (resHeld t (md ht)).imp fun p hp => by
          have hst1eq : st1 = st1' := (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj (Result.ok_injective (hfin.symm.trans hfin'))).2).2).1
          have hp1 : Has (wArena arB) st1 p t.val := by rw [hst1eq]; exact hp.mono (wArena_prefix gB.1)
          cases p <;> (unfold Has RegHolds at hp1 ⊢; simp only [hcs0]; exact hp1))
        hep preY al0 (fun u hu => by
          obtain ⟨⟨alv, ha, x, hx, hxu⟩, hv, hnp⟩ := hu
          refine ⟨⟨alv, by rw [← hst2_fields.2.2.2.1]; exact ha, x, hx, hxu⟩, ?_, hnp⟩
          obtain ⟨nw, prev, hp, hnw, hpreO, hepO, -, -, -, hal⟩ :=
            BeamcProofs.CertCheck.AliveCollect.barrier_table hte hcol bp
          rw [← hepO] at ha
          have heq : alv = nw := BeamcProofs.CertCheck.AliveStep.alive_at_push hal ha
          rw [heq] at hx
          have hltB0 : u < arB0.nodes.val.length := by
            rw [← hxu]
            rcases BeamcProofs.CertCheck.AliveCollect.boundaryAlive_spec hnw x hx with ⟨hxp, -⟩ | hxr
            · have hxp' : x ∈ prev.val := by simpa [BeamcProofs.Ssa.deref_val] using hxp
              have hltY := (al0 prev (hep ▸ hp) x hxp').1
              exact lt_of_lt_of_le hltY (preY.trans (g01.1.trans (gB.1.trans (gBA.1.trans gA2.1)))).length_le
            · rcases resNodes x hxr with ⟨k, hk⟩ | ⟨k, hk⟩ <;>
                exact lt_of_lt_of_le (List.getElem?_eq_some_iff.mp hk).1 (gB.1.trans (gBA.1.trans gA2.1)).length_le
          have hwa : (wArena ar2)[u]? = (wArena arB0)[u]? := by
            obtain ⟨tl, htl⟩ := hpreB2
            simp only [wArena, ← htl, List.map_append]
            exact List.getElem?_append_left (by simpa [List.length_map] using hltB0)
          rwa [hwa] at hv) hst2_fields off memOpen sees known laneA (fun t ht hv => (resV t ht hv).1)
        (fun t htm => dm (bp.2.2.1 t (mt htm)))
        (fun t htm => (l1.2.2.2 t (dm (bp.2.2.1 t (mt htm)))).imp
          (fun h => by
            rcases valsVal t h with ⟨u, hu⟩ | ⟨u, hu⟩
            · exact ⟨u, prefix_getElem? pre1 hu⟩
            · exfalso
              rcases noF with noF0 | ⟨_, _, mgf, resSub, _, _⟩
              · rcases bp.1 with h0 | ⟨e, he, hes, rfl⟩
                · rw [h0] at h; cases h
                · exact absurd hu (noF0 e he hes t h u)
              · exact absurd ⟨u, prefix_getElem? pre1 hu⟩
                  (terms_noFresh_mapGet bp mgf.1 mgf.2.1 (resSub _ hbar) valsVal fa1 t (mt htm)))
          (fun h => (h fa1.2.2.1).1))
        nfE (fun p y hm hr k hkB => by
          have hr2 : Has (wArena arB) st2 p y.val := by
            cases p <;> (unfold Has RegHolds at hr ⊢; simp only [hst2_fields.1, hst2_fields.2.1, ← stAsp, hcs0] at hr ⊢; exact hr)
          exact retP p y hm hr2 k hkB) tab held M' ⟨op', imm', args', ro, es ▸ hk, hcol'⟩ hMvB _ _)
      (fun E ρ φ hcB hE _ e _ h8 ⟨ad, hm_ro, hg_ad⟩ => by
        obtain ⟨hmt_ad, hnf_ad⟩ := slotTree ad 8#u8 hm_ro
        have hgv := hg_ad.2 hmt_ad E ρ φ hcB
        unfold Coh.GoodV at hgv
        rw [ite_eq_right (by simp [hnf_ad])] at hgv
        rw [hgv]
        exact M'.slotStack arB stB E ρ φ preB faB hcB hE ad hm_ro)
      (fun E ρ φ hcB hE evn b kf wd hwd tw hmv u hunc huc hge_b => by
        have hb_in : b ∈ stB0.terms.val := by
          rw [hcs0]; dsimp only
          simpa [BeamcProofs.Ssa.deref_val] using BeamcProofs.CertCheck.Region.contains_mem tw.1
        obtain ⟨ep', w0, hep', hmemA⟩ := hmv
        have out0 := out
        obtain ⟨vv, T, G, Z, Mv, Pa, C, hstA, ⟨⟨arL2, hl2_eq, fgL2, hcb⟩, hrec⟩, ch, hep0, -, hcar0, g12, hlen, hregOK, -, -, -, -⟩ := out
        obtain ⟨-, nw, hMvEq, hnw⟩ := hrec
        have hstB0_mem : stB0.mem.val = cc.val ++ BeamcProofs.CertCheck.FinishBarrier.memWrites ws.val :=
          by rw [hcs0]; dsimp only; exact (barrier_base run out0 ⟨op', imm', args', ro, es ▸ hk, hcol'⟩).2.2.2.2.1
        have hmem_c : ∀ e ∈ stB0.mem.val, arB.nodes.val.length ≤ e.2.2.val → e.2.2.val < arB0.nodes.val.length → e ∈ cc.val := by
          intro e he hge hlt_e
          rw [hstB0_mem] at he
          rcases List.mem_append.mp he with hc | hmw
          · exact hc
          · exfalso
            obtain ⟨j', hj', -, hval⟩ := BeamcProofs.CertCheck.FinishBarrier.mem_memWrites.mp hmw
            have hwlen : ws.val.length = stp'.writes.val.length := run.2.2.2.2.2.2.1
            have hne_s : ws.val[j'].val ≠ ssa_sym.sym.NONE := by
              intro hnone
              have : e.2.2.val = 4294967295 := by rw [← hval, hnone]; exact BeamcProofs.CertCheck.Coh.none_val
              have := gB2.1.length_le; have := faB0.2.2.2.1; omega
            have hm_r := (run.2.2.2.2.2.2.2.1 j' hj' (hwlen ▸ hj')).2.2 hne_s
            rcases resNodes _ hm_r with ⟨k', hk'⟩ | ⟨k', hk'⟩ <;>
              (have hlt' := (List.getElem?_eq_some_iff.mp hk').1; rw [hval] at hlt'; have := gB.1.length_le; omega)
        have hmemM : (ep', w0, b) ∈ Mv.val := by rw [hstA] at hmemA; exact hmemA
        have hmnw : (ep', w0, b) ∈ nw := by
          rw [hMvEq] at hmemM
          rcases List.mem_append.mp hmemM with h0 | h1
          · have hle := hMvB _ h0; dsimp only at hle; omega
          · exact h1
        have noL2 : arL2.overflow = false := by
          cases hh : arL2.overflow
          · rfl
          · exact absurd (faA.2.2.1.symm.trans (fgL2.2.1 hh)) (by decide)
        obtain ⟨-, -, -, -, u0, hunc0, hu01, hu02⟩ := (hnw _ hmnw).resolve_left (by
          rintro ⟨-, hne1, j1, hj1, hj1', h2B1, h2v1, -⟩
          have hcb1 := (hcb rfl faA.2.2.1).1 (u.1, 8#u8, b) huc hge_b
          obtain ⟨-, -, hreg2⟩ := BeamcProofs.CertCheck.ApplyGc.loop2_spec hl2_eq
          dsimp only at hcb1 h2v1
          rcases (hreg2 j1 hj1 hj1').2 with ⟨heq, -⟩ | hf
          · exact absurd (by rw [← h2B1, ← heq, h2v1]) hne1
          · obtain ⟨k', hk'⟩ := (hf noL2).2
            have hlt_r := (List.getElem?_eq_some_iff.mp hk').1
            rw [h2v1] at hlt_r; omega)
        have hspB0 : BeamcProofs.CertCheck.HomesSp.SpTerm (wArena arB0) u.1.val :=
          BeamcProofs.CertCheck.HomesSp.SpTerm.up (wArena_prefix (gBA.1.trans gA2.1)) hunc.2.1.2
        have hkfA_b : ∃ kf, arA.nodes.val[b.val]? = some (.Fresh kf) := by
          rcases hcar0 rfl (u.1, 8#u8, b) huc with
            ⟨-, -, -, -, -, -, w', hw', -⟩ | ⟨-, -, ⟨r, -, -, hn⟩, -⟩ | ⟨-, -, -, -, -, -, -, hvs⟩ | ⟨-, -, -, -, hfr⟩
          · have := (List.getElem?_eq_some_iff.mp hw').1; simp only [wArena, List.length_map] at this; omega
          · have := (List.getElem?_eq_some_iff.mp (hn faB.2.2.1)).1; simp only [wArena, List.length_map] at this; omega
          · rcases hvs faB.2.2.1 with ⟨hv, -⟩ | ⟨hsv, -⟩
            · cases hw' : (wArena arB)[b.val]? with
              | none => simp [hw'] at hv
              | some w' => have := (List.getElem?_eq_some_iff.mp hw').1; simp only [wArena, List.length_map] at this; omega
            · obtain ⟨w', hw', -⟩ := hsv _ .refl
              have := (List.getElem?_eq_some_iff.mp hw').1; simp only [wArena, List.length_map] at this; omega
          · obtain ⟨-, -, kf, hkf⟩ := hfr faA.2.2.1
            exact ⟨kf, hkf⟩
        obtain ⟨kf_b, hkfA_b'⟩ := hkfA_b
        have hkfB0' : arB0.nodes.val[b.val]? = some (.Fresh kf_b) := prefix_getElem? gA2.1 hkfA_b'
        have hexS : (∃ k, arB0.nodes.val[b.val]? = some (.Fresh k)) ∧
            (∃ ep' w0 b0, b0.val = b.val ∧ ep'.val = st.epoch.val + 1 ∧ (ep', w0, b0) ∈ stB0.moved.val) ∧
            ∃ e ∈ stB0.mem.val, e.2.1 = 8#u8 ∧ e.2.2.val = b.val ∧
              BeamcProofs.CertCheck.HomesSp.SpTerm (wArena arB0) e.1.val :=
          ⟨⟨kf_b, hkfB0'⟩, ⟨ep', w0, b, rfl, by rw [← hep0]; exact hep', by
              obtain ⟨-, -, ⟨Tnk, -, hTnk, hne'⟩, -, wi, ⟨v1, -, est'⟩, -⟩ := run
              rw [hTnk op' imm' args' ro (es ▸ hk) hcol'] at hne'
              obtain ⟨ie, ve, -, -, est2⟩ := FinishBarrier.new_epoch_eq hne'
              obtain ⟨-, est3, -⟩ := wi
              rw [hcs0]; dsimp only; rw [est', est3, est2, hstA]; exact hmemM⟩,
            (u.1, 8#u8, b), by rw [hstB0_mem]; exact List.mem_append_left _ huc, rfl, rfl, hspB0⟩
        have hmv_slot : mv b.val = some (R'.mem.read64 (ρ u.1.val)) := by
          dsimp only [mv]
          rw [dif_pos hexS]
          obtain ⟨hm_c, h8_c, he2_c, -⟩ := Classical.choose_spec hexS.2.2
          have hm_c' := hmem_c _ hm_c (he2_c.symm ▸ hge_b) (he2_c.symm ▸ (List.getElem?_eq_some_iff.mp hkfB0').1)
          obtain ⟨i1, hi1, hci1⟩ := List.getElem_of_mem hm_c'
          obtain ⟨i2, hi2, hci2⟩ := List.getElem_of_mem huc
          have hij : i1 = i2 := (hcb rfl faA.2.2.1).2 i1 i2 hi1 hi2
            (by rw [hci1, he2_c]; exact hge_b) (by rw [hci2]; exact hge_b) (UScalar.eq_of_val_eq (by rw [hci1, hci2, he2_c]))
          have he1_eq : (Classical.choose hexS.2.2).1 = u.1 := by
            subst hij
            exact congrArg (·.1) (hci1.symm.trans hci2)
          rw [he1_eq]
          have hsp0 : E.spEntry = pin.sp := hE.1.1.2.1
          rw [evalSp_eq_prefix (wArena_prefix (gBA.1.trans gA2.1)) u.1.val hunc.2.1.2,
              BeamcProofs.CertCheck.CutWalk.evalSp_eq faB.1 hcB.pv hsp0 u.1.val hunc.2.1.2]
        have hnp_b : ¬ Pend ps' b.val := by
          intro hp
          obtain ⟨e, he, -, u', hu', hux⟩ := hp.of_push hrb hbs
          rcases rv e he u' hu' with ⟨k', hk'⟩ | ⟨k', hk'⟩ <;>
            (rw [hux] at hk'
             have := (List.getElem?_eq_some_iff.mp hk').1
             have := pre1.length_le; have := gB.1.length_le; omega)
        have hno_regB0 : ¬ ∃ r', RegHolds stB0 r' b.val := by
          rintro ⟨r', e', he', he1', he2'⟩
          obtain ⟨-, -, ⟨Tnk, -, hTnk, hne'⟩, -, wi, ⟨v1, -, est'⟩, hwsLen, hws, -⟩ := run
          rw [hTnk op' imm' args' ro (es ▸ hk) hcol'] at hne'
          obtain ⟨ie, ve, -, -, est2⟩ := FinishBarrier.new_epoch_eq hne'
          have hr3 : RegHolds st3 r' b.val :=
            ⟨e', by rw [show st3.regs = stB0.regs from by rw [hcs0]; dsimp only; rw [est']]; exact he', he1', he2'⟩
          have hcb1 := (hcb rfl faA.2.2.1).1 (u.1, 8#u8, b) huc hge_b
          dsimp only at hcb1
          rcases wi.2.2.2.2 _ _ hr3 with ⟨⟨e2, he2, -, he22⟩, -⟩ | ⟨j', hj', hlj, -, hval⟩
          · have heV : e2 ∈ vv.val := by rw [est2, hstA] at he2; exact he2
            obtain ⟨j2, hlj2, hje2⟩ := List.mem_iff_getElem.mp heV
            have hlj2' : j2 < stB.regs.val.length := by rw [← hlen]; exact hlj2
            have he2_b : vv.val[j2].2 = b := by rw [hje2]; exact UScalar.eq_of_val_eq he22
            obtain ⟨-, -, hreg2⟩ := BeamcProofs.CertCheck.ApplyGc.loop2_spec hl2_eq
            rcases (hreg2 j2 hlj2' hlj2).2 with ⟨heq, -⟩ | hf
            · have hb_lt := ((base _ (fun _ => ba1) (pf.1.mono g01)).1 faB.2.2.1).2.1 _ _ ⟨stB.regs.val[j2], List.getElem_mem hlj2', rfl, rfl⟩
              have hval_eq : vv.val[j2].2.val = stB.regs.val[j2].2.val := congrArg UScalar.val heq
              rw [he2_b] at hval_eq
              exact absurd (hval_eq ▸ hb_lt) (Nat.not_lt_of_ge hge_b)
            · obtain ⟨k', hk'⟩ := (hf noL2).2
              have hlt_r := (List.getElem?_eq_some_iff.mp hk').1
              rw [he2_b] at hlt_r; omega
          · rcases hval with ⟨hne', heq⟩ | ⟨-, hge'⟩
            · have hmem_r : ws.val[j'].val ∈ (alloc.vec.Vec.deref res).val := (hws j' hlj (by omega)).2.2 hne'
              have hlt_r : ws.val[j'].val.val < ar1.nodes.val.length := by
                rcases resNodes _ hmem_r with ⟨k', hk'⟩ | ⟨k', hk'⟩ <;> exact (List.getElem?_eq_some_iff.mp hk').1
              have := gB.1.length_le; rw [heq] at hge_b; omega
            · rcases hge' with hge' | hovf
              · exact absurd (List.getElem?_eq_some_iff.mp hkfA_b').1 (Nat.not_lt_of_ge hge')
              · rw [faB0.2.2.1] at hovf; cases hovf
        have hnp_none : (npin b.val).isSome = false := by
          obtain ⟨-, -, -, -, _, _, _, -, -, -, -, -, -, -, -, -, -, pn0, -⟩ := coh
          cases hnp : npin b.val with
          | none => rfl
          | some wv =>
            have hlt := (pn0 b.val wv hnp).1
            have := preB.length_le; dsimp only at hlt; omega
        have hpin_b : barPin ps' npin fz st2 R' mv b.val =
            some (R'.mem.read64 (ρ u.1.val)) := by
          unfold barPin
          have hfz_b : fz b.val = none := by
            have hlt_b : ar1.nodes.val.length ≤ b.val := le_trans gB.1.length_le hge_b
            by_cases hmg : ∃ (flag flagReg : U32),
                MapGetFlag ar st psT step psT.lits npin flag ∧
                (∀ bar, ps'.bars.val[psT.bars.val.length]? = some bar →
                  ∀ y ∈ bar.results.val, (∃ k, ar.nodes.val[y.val]? = some (.Val k)) ∨ y = flag) ∧
                (∀ p, Has (wArena ar2) st2 p flag.val → p = .reg flagReg.val) ∧
                (∀ bar, ps'.bars.val[psT.bars.val.length]? = some bar →
                  bar.op = certcheck_mach.path_check.B_PRIM ∧ bar.imm.val[0]? = some 11#u64) ∧
                RegHolds st2 flagReg flag.val
            · simp only [fz, dite_eq_left hmg]
              have hne_b : b.val ≠ hmg.choose.val := by
                intro heq; rw [heq] at hge_b
                obtain ⟨kf, hkf⟩ := hmg.choose_spec.choose_spec.1.1
                have hlt_f : hmg.choose.val < ar.nodes.val.length := by
                  simpa [wArena] using (List.getElem?_eq_some_iff.mp hkf).1
                have hle1 := pre1.length_le
                have hle2 := gB.1.length_le
                omega
              rw [ite_eq_right hne_b]
              simp only [fz0, fzOf]
              rw [ite_eq_right (by omega)]
            · simp only [fz, dite_eq_right hmg, fz0, fzOf]
              rw [ite_eq_right (by omega)]
          have hno_reg2 : ¬ ∃ r', RegHolds st2 r' b.val := by simpa [RegHolds, hst2_fields.1] using hno_regB0
          rw [ite_eq_right hnp_b, dite_eq_right hno_reg2, ite_eq_right (by simp [hnp_none]), ite_eq_right hnp_b, hmv_slot]
        have hsub_tts := BeamcProofs.CertCheck.ApplySrcProjs.apply_src_projs_tts_sub hasp
        have hb_in2 : b ∈ st2.terms.val := hsub_tts.1 b (by rw [← stAsp]; exact hb_in)
        rcases (known E hE).2 b hb_in2 with hl | ⟨-, wp, x, hwp, hrep_x, hobj_b⟩
        · exfalso
          obtain ⟨u0, hu0, -⟩ := hl
          have hfr : ar2.nodes.val[b.val]? = some (.Fresh kf_b) := prefix_getElem? hpreB2 hkfB0'
          rw [hfr] at hu0; cases hu0
        have hwp_eq : wp = R'.mem.read64 (ρ u.1.val) := Option.some.inj (hwp.symm.trans hpin_b)
        rw [hwp_eq] at hrep_x
        have hobj_b0 : BeamcProofs.CertCheck.FactDefs.ObjFacts stB0 b x :=
          ⟨fun e he h1 => hobj_b.1 e (hsub_tts.2.1 e (by rw [← stAsp]; exact he)) h1,
           fun e he h1 => hobj_b.2 e (hsub_tts.2.2 e (by rw [← stAsp]; exact he)) h1⟩
        have tw2 : BeamcProofs.CertCheck.Region.TermWord b kf wd stB0 := by
          rw [hcs0]
          exact tw
        obtain ⟨hlt_b, hz_b⟩ := BeamcProofs.CertCheck.HeapZoneOf.termWord_region
          (fun a x h => M.heap a x h) hrep_x hobj_b0 tw2
        exact ⟨hlt_b, hz_b⟩)
      (fun ym w hmy => by
        rw [show mv = fun y => _ from rfl] at hmy
        dsimp only at hmy
        split at hmy
        · rename_i hexS
          have hRw : R'.mem.read64 (BeamcProofs.CertCheck.CutWalk.evalSp pin.sp (wArena arB0)
              (Classical.choose hexS.2.2).1.val) = w := Option.some.inj hmy
          obtain ⟨kf_y, hkf_y⟩ := hexS.1
          obtain ⟨ep1, w1, b1, hb1, hep1, hm1⟩ := hexS.2.1
          obtain ⟨hm_e, h8_e, he2_e, hsp_e⟩ := Classical.choose_spec hexS.2.2
          have out0 := out
          obtain ⟨vv, T, G, Z, Mv, Pa, C, hstA, ⟨⟨arL2, hl2_eq, fgL2, hcb⟩, hrec⟩, ch, hep0, -, hcar0, -, -, hregOK, -, -, -, -⟩ := out
          have hstB0_mem : stB0.mem.val = cc.val ++ BeamcProofs.CertCheck.FinishBarrier.memWrites ws.val :=
            by rw [hcs0]; dsimp only; exact (barrier_base run out0 ⟨op', imm', args', ro, es ▸ hk, hcol'⟩).2.2.2.2.1
          have hstB0_moved : stB0.moved = Mv := by
            obtain ⟨-, -, ⟨Tnk, -, hTnk, hne⟩, -, wi, ⟨v1, -, est'⟩, -⟩ := run
            rw [hTnk op' imm' args' ro (es ▸ hk) hcol'] at hne
            obtain ⟨ie, ve, -, -, est2⟩ := FinishBarrier.new_epoch_eq hne
            obtain ⟨-, est3, -⟩ := wi
            rw [hcs0]; dsimp only; rw [est', est3, est2, hstA]
          obtain ⟨-, nw, hMvEq, hnw⟩ := hrec
          have hmnw : (ep1, w1, b1) ∈ nw := by
            rw [hstB0_moved, hMvEq] at hm1
            rcases List.mem_append.mp hm1 with h0 | h1
            · have hle := hMvB _ h0; dsimp only at hle; rw [hep0] at hle; omega
            · exact h1
          have noL2 : arL2.overflow = false := by
            cases hh : arL2.overflow
            · rfl
            · exact absurd (faA.2.2.1.symm.trans (fgL2.2.1 hh)) (by decide)
          have hm_c : Classical.choose hexS.2.2 ∈ cc.val := by
            have hm_e' : Classical.choose hexS.2.2 ∈ cc.val ++ BeamcProofs.CertCheck.FinishBarrier.memWrites ws.val :=
              hstB0_mem ▸ hm_e
            rcases List.mem_append.mp hm_e' with hc | hmw
            · exact hc
            · exfalso
              obtain ⟨-, ha, -⟩ := run.2.2.2.2.2.2.2.2.2.2.2.vals _ hmw
              unfold certcheck_mach.ctx_x_reg_addr at ha
              obtain ⟨⟨b', k⟩, hbo', ha⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp ha
              obtain ⟨n', hn', ha⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp ha
              have hgn' : ar1.nodes.val[b'.val]? = some .Ctx := by
                cases n' <;> simp at ha
                exact BeamcProofs.CertCheck.MemReadSem.get_ok hn'
              have hgnB0 : (wArena arB0)[b'.val]? = some .Ctx := by
                have h1 := prefix_getElem? (gB.1.trans (gBA.1.trans gA2.1)) hgn'
                exact BeamcProofs.CertCheck.Rebuild.w_plain h1 (by simp [decodeLeaf])
              have hreach : Reaches (wArena arB0) (Classical.choose hexS.2.2).1.val b'.val := by
                have hboB0 := BeamcProofs.CertCheck.Coh.base_off_prefix' (gB.1.trans (gBA.1.trans gA2.1)) hbo'
                exact base_off_reaches hboB0
              obtain ⟨w', hw', hspw⟩ := hsp_e b'.val hreach
              rw [hgnB0] at hw'; cases hw'; simp [BeamcProofs.CertCheck.HomesSp.SpAddrNode] at hspw
          obtain ⟨-, -, -, -, hge_b1, u1, hunc1, -, hu12⟩ := (hnw _ hmnw).resolve_left (by
            rintro ⟨-, hne1, j1, hj1, hj1', h2B1, h2v1, -⟩
            have hge_y0 : arB.nodes.val.length ≤ ym := by
              rcases (hregOK j1 hj1 hj1').2 with ⟨heq, -⟩ | hf
              · exact absurd (by rw [← h2B1, ← heq, h2v1]) hne1
              · rw [h2v1] at hf; exact hb1 ▸ (hf faA.2.2.1).1
            have hcb1 := (hcb rfl faA.2.2.1).1 (Classical.choose hexS.2.2) hm_c (he2_e.symm ▸ hge_y0)
            obtain ⟨-, -, hreg2⟩ := BeamcProofs.CertCheck.ApplyGc.loop2_spec hl2_eq
            dsimp only at hcb1 h2v1
            rcases (hreg2 j1 hj1 hj1').2 with ⟨heq, -⟩ | hf
            · exact absurd (by rw [← h2B1, ← heq, h2v1]) hne1
            · obtain ⟨k', hk'⟩ := (hf noL2).2
              have hlt_r := (List.getElem?_eq_some_iff.mp hk').1
              rw [h2v1, hb1, ← he2_e] at hlt_r; omega)
          have hge_y : arB.nodes.val.length ≤ ym := hb1 ▸ hge_b1 faA.2.2.1
          obtain ⟨i1, hi1, hci1⟩ := List.getElem_of_mem hm_c
          obtain ⟨i2, hi2, hci2⟩ := List.getElem_of_mem hu12
          have hij : i1 = i2 := (hcb rfl faA.2.2.1).2 i1 i2 hi1 hi2
            (by rw [hci1, he2_e]; exact hge_y) (by rw [hci2, hb1]; exact hge_y)
            (UScalar.eq_of_val_eq (by rw [hci1, hci2, he2_e, hb1]))
          have he1_eq : (Classical.choose hexS.2.2).1 = u1.1 := by
            subst hij
            exact congrArg (·.1) (hci1.symm.trans hci2)
          refine .inr ⟨hge_y, Classical.choose hexS.2.2, hm_c, h8_e, he2_e.symm ▸ hge_y, he2_e,
            fun e' he' hge' hy' => ?_, fun E ρ φ hcB hE => ?_⟩
          · obtain ⟨j1, hj1, hcj1⟩ := List.getElem_of_mem he'
            obtain ⟨j2, hj2, hcj2⟩ := List.getElem_of_mem hm_c
            have hij' : j1 = j2 := (hcb rfl faA.2.2.1).2 j1 j2 hj1 hj2
              (by rw [hcj1]; exact hge') (by rw [hcj2, he2_e]; exact hge_y)
              (UScalar.eq_of_val_eq (by rw [hcj1, hcj2, hy', he2_e]))
            subst hij'; exact congrArg (·.1) (hcj1.symm.trans hcj2)
          · have hsp0 : E.spEntry = pin.sp := hE.1.1.2.1
            have hsp_b : BeamcProofs.CertCheck.HomesSp.SpTerm (wArena arB) (Classical.choose hexS.2.2).1.val :=
              he1_eq ▸ hunc1.2.1.2
            rw [← hRw, evalSp_eq_prefix (wArena_prefix (gBA.1.trans gA2.1)) _ hsp_b,
                BeamcProofs.CertCheck.CutWalk.evalSp_eq faB.1 hcB.pv hsp0 _ hsp_b]
        · rename_i hnotS
          split at hmy
          · rename_i hex
            have hRw : R'.reg (Classical.choose hex).val = w := Option.some.inj hmy
            obtain ⟨hrc_root, -, hnr, ep', w0, b, hby, hep', hmem, hw0T, hrc_st⟩ := Classical.choose_spec hex
            have out0 := out
            obtain ⟨vv, T, G, Z, Mv, Pa, C, hstA, ⟨⟨arL2, hl2_eq, fgL2, hcb⟩, hrec⟩, ch, hep0, -, -, -, -, hregOK, -, -, -, -⟩ := out
            have hstB0_moved : stB0.moved = Mv := by
              obtain ⟨-, -, ⟨Tnk, -, hTnk, hne⟩, -, wi, ⟨v1, -, est'⟩, -⟩ := run
              rw [hTnk op' imm' args' ro (es ▸ hk) hcol'] at hne
              obtain ⟨ie, ve, -, -, est2⟩ := FinishBarrier.new_epoch_eq hne
              obtain ⟨-, est3, -⟩ := wi
              rw [hcs0]; dsimp only; rw [est', est3, est2, hstA]
            have hstB0_mem : stB0.mem.val = cc.val ++ BeamcProofs.CertCheck.FinishBarrier.memWrites ws.val :=
              by rw [hcs0]; dsimp only; exact (barrier_base run out0 ⟨op', imm', args', ro, es ▸ hk, hcol'⟩).2.2.2.2.1
            have hmemA : (ep', w0, b) ∈ stA.moved.val := by rw [hstA, ← hstB0_moved]; exact hmem
            have hepB : ep'.val = stB.epoch.val + 1 := by rw [hep0]; exact hep'
            obtain ⟨-, nw, hMvEq, hnw⟩ := hrec
            have hmnw : (ep', w0, b) ∈ nw := by
              rw [hstA, hMvEq] at hmemA
              rcases List.mem_append.mp hmemA with h0 | h1
              · have hle := hMvB _ h0; dsimp only at hle; rw [hep0] at hle; omega
              · exact h1
            have noL2 : arL2.overflow = false := by
              cases hh : arL2.overflow
              · rfl
              · exact absurd (faA.2.2.1.symm.trans (fgL2.2.1 hh)) (by decide)
            have hnc : ¬ ∃ e ∈ cc.val, arB.nodes.val.length ≤ e.2.2.val ∧ e.2.2.val = ym := by
              rintro ⟨e, he, hge_e, hyeq⟩
              have hcb1 := (hcb rfl faA.2.2.1).1 e he hge_e
              rcases hnw _ hmnw with ⟨_, hne1, j1, hj1, hj1', h2B1, h2v1, -⟩ | ⟨-, -, -, -, hge1, u1, hunc1, -, hu12⟩
              · obtain ⟨-, -, hreg2⟩ := BeamcProofs.CertCheck.ApplyGc.loop2_spec hl2_eq
                dsimp only at hcb1 h2v1
                rcases (hreg2 j1 hj1 hj1').2 with ⟨heq, -⟩ | hf
                · exact absurd (by rw [← h2B1, ← heq, h2v1]) hne1
                · obtain ⟨k', hk'⟩ := (hf noL2).2
                  have hlt_r := (List.getElem?_eq_some_iff.mp hk').1
                  rw [h2v1, hby, ← hyeq] at hlt_r; omega
              · exact hnotS ⟨hex.choose_spec.2.1, ⟨ep', w0, b, hby, hep', hmem⟩,
                  (u1.1, 8#u8, b), by rw [hstB0_mem]; exact List.mem_append_left _ hu12, rfl, hby,
                  BeamcProofs.CertCheck.HomesSp.SpTerm.up (wArena_prefix (gBA.1.trans gA2.1)) hunc1.2.1.2⟩
            obtain ⟨_, hne, j, hj1, hj2, he1, he2, _⟩ := (hnw _ hmnw).resolve_right (by
              rintro ⟨-, -, -, -, hge1, u1, -, -, hu12⟩
              exact hnc ⟨(u1.1, 8#u8, b), hu12, hge1 faA.2.2.1, hby⟩)
            have hrk := hregOK j hj1 hj2
            have hge : arB.nodes.val.length ≤ b.val := by
              rcases hrk.2 with ⟨heq, -⟩ | hf
              · exact absurd (by rw [← he1, ← he2]; exact heq.symm) hne
              · rw [he2] at hf; exact (hf faA.2.2.1).1
            exact .inl ⟨hby ▸ hge, (by rwa [hcs0] at hnr), hnc, ep', w0, b, hby, hepB, hmemA,
              hw0T.imp id (fun ⟨hik, hlf⟩ E ρ φ hcB hE evn vw cvB hpinB => by
                have heldB : ∀ b ∈ st.terms.val, ∃ x, FullRepr E.view (ρ b.val) x ∧
                    BeamcProofs.CertCheck.FactDefs.ObjFacts st b x := fun b hbt => by
                  have hbtY : b ∈ y.2.1.terms.val := by rwa [← hterms]
                  rcases hE.2.known.1.2 b hbtY with ⟨u, hu, ty⟩ | ⟨_, wv, x, hnp, hlr, ho⟩
                  · have hvl0 := BeamcProofs.CertCheck.PendFree.val_isValue (prefix_getElem? preY hu)
                    have hvlB := BeamcProofs.CertCheck.PendFree.val_isValue (prefix_getElem? (preY.trans preB) hu)
                    have hlive : E.live b.val :=
                      cvB b.val (.inl (.inr (.inr (.inr (.inr ⟨b, by rw [stepB.2.2.2.2.2.2.2.1]; exact hbt, rfl⟩))))) arB ⟨List.prefix_refl _, id⟩
                        faB.2.2.1 faB.2.2.2.1 faB.1 b.val .refl hvlB
                    obtain ⟨t', x, hvn', hr'⟩ := hcB.pv.value b.val hlive hvlB
                    have hnp_b : ¬ Pend psT b.val :=
                      pf.1 b.val (.inl (.inr (.inr (.inr (.inr ⟨b, hbt, rfl⟩))))) ar ⟨List.prefix_refl _, id⟩
                        fa.2.2.1 fa.2.2.2.1 fa.1 b.val .refl hvl0
                    have hvnE := hvn'
                    rw [evn, excVn_keep hnp_b] at hvnE
                    have htEq : t' = .Term :=
                      BeamcProofs.CertCheck.BranchFactsOf.termLeaf_lane R gcG hA ht hr vo.1 lane hu ty hvnE
                    subst htEq
                    exact ⟨x, hr', nf.val b x hvl0 hvnE⟩
                  · have hlt_b : b.val < ar.nodes.val.length := by
                      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, pn_coh, -⟩ := coh
                      exact (pn_coh b.val wv hnp).1
                    have hsn_b : BeamcProofs.CertCheck.Live.StateNode st b.val :=
                      .inr (.inr (.inr (.inr ⟨b, hbt, rfl⟩)))
                    have hpw : ρ b.val = wv := (hpinB b.val wv (by simp [hfz_none_of_state b.val hlt_b hsn_b, hnp])).2
                    exact ⟨x, by rw [hpw]; exact hlr, ho.keep (.of_eq (TagsWalk.step_facts ss.1).1)⟩
                rcases (BeamcProofs.CertCheck.CmpOperands.known_cases hik).2 with hwT | hf | hi | hl
                · obtain ⟨x, hr', -⟩ := heldB w0 (by simpa [BeamcProofs.Ssa.deref_val] using hwT)
                  exact ⟨x, hr'⟩
                · obtain ⟨m0, hm0, hw0⟩ := hE.2.view
                  rw [hE.2.epoch, hep] at hm0
                  exact BeamcProofs.CertCheck.FieldVal.isField_repr hf
                    (BeamcProofs.CertCheck.Coh.PathVal.of_prefix (wArena_prefix gB.1) hcB.pv) hm0 hw0 heldB
                · obtain ⟨_, hk, -⟩ := BeamcProofs.CertCheck.CmpOperands.imm_repr hi
                  rcases hlf with ⟨_, _, hnd⟩ | ⟨_, hnd⟩ <;> rw [hk] at hnd <;> cases hnd
                · unfold certcheck_mach.is_literal at hl
                  obtain ⟨n, hn, hb⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hl
                  have hk := BeamcProofs.CertCheck.ArenaOk.get_ok hn
                  cases n with
                  | Literal _ =>
                    rcases hlf with ⟨_, _, hnd⟩ | ⟨_, hnd⟩ <;> rw [hk] at hnd <;> cases hnd
                  | _ => simp at hb),
              Classical.choose hex, hrc_root, stepB.2.1 _ _ hrc_st, hRw⟩
          · cases hmy)
  · -- the pending results
    intro stp' ws cc arA stA stN v st3 run op1 imm1 args1 roots1 sv hk1 hsv hgb arB stB out x hx
    obtain ⟨stepB, gBA, gA2, -, -, -, -, -, base⟩ := barrier_base run out
      ⟨op', imm', args', ro, (Option.some.inj (run.1.symm.trans hstp)) ▸ hk, hcol'⟩
    have gB : Grows ar1 arB := stepB.1
    have gB2 : Grows arB ar2 := BeamcProofs.CertCheck.LiveWalk.grows_trans gBA (BeamcProofs.CertCheck.LiveWalk.grows_trans gA2 gAsp)
    have faB : Facts arB := BeamcProofs.CertCheck.Walk.facts_back' (a := (arB, stB)) (b := (ar2, st2))
      ⟨gB2.1, gB2.2⟩ fa2
    have g0B : Grows ar arB := BeamcProofs.CertCheck.LiveWalk.grows_trans g01 gB
    obtain ⟨k, hkx⟩ | ⟨j, hjx⟩ :
        (∃ k, ar.nodes.val[x]? = some (.Val k)) ∨ ∃ j, ar.nodes.val[x]? = some (.Fresh j) := by
      obtain ⟨e, he, -, u, hu, rfl⟩ := hx.of_push hrb hbs
      exact rv e he u hu
    · have hkB := prefix_getElem? g0B.1 hkx
      have cvB : Cov (fun i => ¬ Pend ps' i) arB stB := (base _ (fun _ => ba1) ((pf.1.monoL down).mono g01)).2
      have hsub_y : ∀ b ∈ y.2.1.ctx_slots.val, b ∈ y.2.1.terms.val :=
        BeamcProofs.CertCheck.CtxSlotsSub.ctxSub_tgtAt R gcG ht (.inl hr) fy
      have hsub_st : ∀ b ∈ st.ctx_slots.val, b ∈ st.terms.val := by
        have rs := ss.1.2.2.2.2.2
        have ec : st.ctx_slots = y.2.1.ctx_slots := rs.2.2.2.2.2.2.2.2.2.2.2.2.2.2
        have et : st.terms = y.2.1.terms := rs.2.2.1
        rw [ec, et]; exact hsub_y
      obtain ⟨cs, hcs⟩ := hc
      have hsub1 : ∀ b ∈ st1.ctx_slots.val, b ∈ st1.terms.val := by
        obtain ⟨hrun1, hg, hst2, hvt, wi, ⟨_, _, est'⟩, -⟩ := run
        obtain ⟨Tnk, -, hTnk, hne2⟩ := hst2
        have hTnk_eq : Tnk = stA.terms := hTnk op' imm' args' ro ((Option.some.inj (hrun1.symm.trans hstp)) ▸ hk) hcol'
        have hne := BeamcProofs.CertCheck.FinishBarrier.new_epoch_eq hne2
        have hsubA := BeamcProofs.CertCheck.CtxSlotsSub.barrierGc_ctx_sub R hg hsub_st
        have ec : st1.ctx_slots = stA.ctx_slots := by
          rw [est', wi.2.1]; dsimp only
          rcases hne with ⟨_, _, -, -, he⟩; rw [he]
        have et : st1.terms.val = stA.terms.val ++ terms.deref.val := by
          rw [est', wi.2.1, hvt]
          rcases hne with ⟨_, _, -, -, he⟩; rw [he]; dsimp only; rw [hTnk_eq]
        intro b hb
        rw [ec] at hb
        rw [et]; exact List.mem_append_left _ (hsubA b hb)
      refine ⟨.inl ⟨k, hkB⟩, fun _ => ⟨fun h => ?_, fun h => ?_, fun b hb he => ?_, fun p hp h => ?_⟩⟩
      · exact BeamcProofs.CertCheck.PendFree.reachL_here (cvB x h) faB.2.2.1 faB.2.2.2.1 faB.1 x .refl
          (BeamcProofs.CertCheck.PendFree.val_isValue hkB) hx
      · exact BeamcProofs.CertCheck.PendFree.reachL_here
          (pf2.1 x (by
            have hst2_eq_ := hst2_fields
            have hsub_tts := BeamcProofs.CertCheck.ApplySrcProjs.apply_src_projs_tts_sub hasp
            rcases h with (⟨e, he, rfl⟩ | ⟨e, he, heq⟩ | ⟨e, he, rfl⟩ | ⟨e, he, rfl⟩ | ⟨e, he, rfl⟩) | ⟨hne, rfl⟩
            · exact .inl (.inl ⟨e, by rw [hst2_eq_.1, hcs]; exact he, rfl⟩)
            · exact .inl (.inr (.inl ⟨e, by rw [hst2_eq_.2.1, hcs]; exact he, heq⟩))
            · exact .inl (.inr (.inr (.inl ⟨e, hsub_tts.2.1 e (by rw [← stAsp, hcs]; exact he), rfl⟩)))
            · exact .inl (.inr (.inr (.inr (.inl ⟨e, hsub_tts.2.2 e (by rw [← stAsp, hcs]; exact he), rfl⟩))))
            · exact .inl (.inr (.inr (.inr (.inr ⟨e, hsub_tts.1 e (by rw [← stAsp, hcs]; exact he), rfl⟩))))
            · exact .inr ⟨by
                have hfl : st2.flags = stB.flags := by
                  obtain ⟨_, _, _, h⟩ := (BeamcProofs.CertCheck.CutWalk.apply_src_projs_fields hasp).2.2.1
                  exact by rw [h]
                rw [hfl, hcs]; exact hne, by
                have hfl : st2.flags = stB.flags := by
                  obtain ⟨_, _, _, h⟩ := (BeamcProofs.CertCheck.CutWalk.apply_src_projs_fields hasp).2.2.1
                  exact by rw [h]
                rw [hfl, hcs]⟩))
          fa2.2.2.1 fa2.2.2.2.1 fa2.1 x .refl
          (BeamcProofs.CertCheck.PendFree.val_isValue (prefix_getElem? gB2.1 hkB)) hx
      · subst he
        exact BeamcProofs.CertCheck.PendFree.reachL_here
          (pf2.1 b.val (.inl (.inr (.inr (.inr (.inr ⟨b, (BeamcProofs.CertCheck.ApplySrcProjs.apply_src_projs_tts_sub hasp).1 b (by rw [← hcs]; exact hsub1 b hb), rfl⟩))))))
          fa2.2.2.1 fa2.2.2.2.1 fa2.1 b.val .refl
          (BeamcProofs.CertCheck.PendFree.val_isValue (prefix_getElem? gB2.1 hkB)) hx
      · exact BeamcProofs.CertCheck.PendFree.reachL_here (((pf.2.1 p (hsub p hp)).monoL down).mono g0B) faB.2.2.1
          faB.2.2.2.1 faB.1 x h (BeamcProofs.CertCheck.PendFree.val_isValue hkB) hx
    · have hjB := prefix_getElem? g0B.1 hjx
      exact ⟨.inr ⟨j, hjB⟩, fun ⟨k, hk⟩ => by rw [hjB] at hk; cases hk⟩
  · -- InArena (arB, stB)
    exact BeamcProofs.CertCheck.BarrierInArena.inArena_barParts R bp
      (BeamcProofs.CertCheck.InArenaWalk.inArena_tgtAt R gcG ht (.inl hr) fa)
      hom rv faB0.2.2.1 hMv (by
        intro b hb
        have hsub1 : ∀ b ∈ st.ctx_slots.val, b ∈ st.terms.val := by
          have rs := ss.1.2.2.2.2.2
          rw [rs.2.2.2.2.2.2.2.2.2.2.2.2.2.2, rs.2.2.1]
          exact BeamcProofs.CertCheck.CtxSlotsSub.ctxSub_tgtAt R gcG ht (.inl hr) fy
        obtain ⟨cs, hcs⟩ := hc
        exact hsub1 b (by rw [← hcs] at hb; exact hb))
  · intro cs hcs E ρ φ coh' b k w hw hcr
    have hmem : b ∈ cs.val := by
      unfold certcheck_mach.cursor_region_of at hcr
      split at hcr
      · obtain ⟨b1, hb1, hcr⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hcr
        split at hcr
        · rename_i ht
          have hb1t : certcheck_mach.contains (alloc.vec.Vec.deref cs) b = ok true := by
            simpa [ht] using hb1
          simpa [BeamcProofs.Ssa.deref_val] using
            BeamcProofs.CertCheck.Region.contains_mem hb1t
        · exact absurd (Result.ok_injective hcr) (by simp [certcheck_mach.RG_NONE, certcheck_mach.RG_CURSOR])
      · exact absurd (Result.ok_injective hcr) (by simp [certcheck_mach.RG_NONE, certcheck_mach.RG_CURSOR])
    have hop_eq : op' = op := BeamcProofs.CertCheck.CutEndLabel.barrierEv_op hi hstp hk
    have himm_eq : imm' = imm := barrierEv_imm hi hstp hk
    have hnb : certcheck_mach.path_check.is_bs_start_match_barrier op (alloc.vec.Vec.deref imm) = ok false := by
      unfold certcheck_mach.path_check.is_bs_start_match_barrier
      rcases noBsm with hne | hkey
      · rw [if_neg (by rwa [← hop_eq])]
      · by_cases hopB : op = certcheck_mach.path_check.B_PRIM
        · rw [if_pos hopB]
          by_cases hlen : Slice.len (alloc.vec.Vec.deref imm) = 1#usize
          · rw [if_pos hlen]
            have h0 : 0 < imm.val.length := by
              have : (Slice.len (alloc.vec.Vec.deref imm)).val = 1 := congrArg UScalar.val hlen
              have hl : imm.val.length = 1 := by simpa [Slice.len, BeamcProofs.Ssa.deref_val] using this
              omega
            have hidx : Slice.index_usize (alloc.vec.Vec.deref imm) 0#usize = ok (imm.val[0]'h0) := by
              unfold Slice.index_usize
              simp [BeamcProofs.Ssa.deref_val, h0]
            rw [hidx]
            unfold certcheck_mach.path_check.PRIM_BS_START_MATCH
            simp only [bind_ok]
            have : imm.val[0]'h0 ≠ UScalar.cast .U64 ssa.PRIM_BS_START_MATCH := by
              intro heq
              exact hkey (by rw [himm_eq, List.getElem?_eq_getElem h0, heq])
            simp [this]
          · rw [if_neg hlen]
        · rw [if_neg hopB]
    obtain ⟨vals', ar1', arB', res', terms', st1'', stB', psMid', psAsp', hbp', hf1'', hstB_eq, hasp'⟩ :=
      tgtEvent_barrier_ctx_eq hnb hte
    obtain ⟨-, ear1, eres, eterms⟩ := barParts_det bp hbp'
    subst ear1; subst eres; subst eterms
    obtain ⟨-, -, ⟨_, _, _, hst2A⟩, -⟩ := BeamcProofs.CertCheck.CutWalk.apply_src_projs_fields hasp
    obtain ⟨-, -, ⟨_, _, _, hst2A'⟩, -⟩ := BeamcProofs.CertCheck.CutWalk.apply_src_projs_fields hasp'
    have hdet := hf1''.symm.trans hfin
    have hst_eq : stB = st1 := by
      have hcs_eq : stB.ctx_slots = stB'.ctx_slots := by rw [← hst2A]; rw [hst2A']
      have hst1_eq : st1'' = st1 := by
        simp only [ok.injEq, Prod.mk.injEq] at hdet
        exact hdet.2.2.1
      rw [hcs, hstB_eq, hst1_eq] at hcs_eq
      rw [hcs]; exact congrArg (fun c => { st1 with ctx_slots := c }) hcs_eq
    have hcs_eq : cs = st1.ctx_slots := by
      have : ({ st1 with ctx_slots := cs } : certcheck_mach.MState).ctx_slots = st1.ctx_slots := by
        rw [← hcs, hst_eq]
      exact this
    have hcr1 : certcheck_mach.cursor_region_of st1 b k w = ok certcheck_mach.RG_CURSOR := by
      unfold certcheck_mach.cursor_region_of at hcr ⊢
      simpa [hcs_eq] using hcr
    have hmem2 : b ∈ st2.ctx_slots.val := by rw [hst2A]; dsimp only; rw [hcs]; exact hmem
    have hblt : b.val < ar2.nodes.val.length := sia2.2.2.2.2 b hmem2
    exact M.cursorPost ar2 st1 E ρ φ coh' b k w hw hcr1 hmem2 hblt
  · -- AspFacts
    intro vals' ar1' res' terms' arB' stB' psMid' psAsp' bp' _ _
    obtain ⟨earB, estT, estG, estZ, estE⟩ := barParts_det_pre bp bp'
    have hnoB : arB.overflow = false :=
      BeamcProofs.CertCheck.LiveWalk.ovf_of_grows ⟨hpreB2, hovB2⟩ fa2.2.2.1
    have hMvY : ∀ m ∈ y.2.1.moved.val, m.1.val ≤ y.2.1.epoch.val :=
      (BeamcProofs.CertCheck.MovedRec.tgtAt_upTo R ht hr).1
    have hMvSt : ∀ m ∈ st.moved.val, m.1.val ≤ st.epoch.val := by
      have sf := BeamcProofs.CertCheck.TagsWalk.step_facts ss.1
      rw [sf.2.1, ss.1.2.2.2.2.1]; exact hMvY
    have htY := tfsEpochLe_of_tgtAt R gcG ht hr fy.2.2.1 (by
      have := coh.2.2.1
      exact BeamcProofs.CertCheck.Walk.regionBelow_mono (by exact ⟨List.prefix_refl _, id⟩) this)
      coh.2.1
    have htSt := tfsEpochLe_of_step ss.1 htY ss.1.2.2.2.2.2.2.2.1 coh.2.2.1
    obtain ⟨-, htg_lt, hsz_lt⟩ := tfsEpochLe_of_barParts_lt R bp htSt coh.2.2.1 hMvSt coh.2.1 hnoB
    refine ⟨by rw [earB, estG, estE]; exact htg_lt,
      by rw [earB, estZ, estE]; exact hsz_lt,
      M.heap,
      fun M0 a x hM0 hs => by
        rw [estE, ← hst2_fields.2.2.2.1] at hM0
        have hmem := Option.some.inj (memOpen.1.symm.trans hM0)
        subst hmem
        exact memOpen.2 a x hs,
      ⟨σt'.m.mem, by rw [estE, ← hst2_fields.2.2.2.1]; exact memOpen.1⟩,
      ?_⟩
    intro t htB hval ty' x' hvnE
    rw [estT] at htB; rw [earB] at hval
    have hvn0 : vn t.val = some (ty', x') := excVn_term hvnE
    have hlt_y : t.val < (wArena y.1).length := by
      by_contra hge
      rw [BeamcProofs.CertCheck.PathValBridge.wArena_getElem?] at hval
      cases h0 : arB.nodes.val[t.val]? with
      | none => simp [h0] at hval
      | some nd =>
        have hnd2 := prefix_getElem? hpreB2 h0
        have hval2 : (wArena ar2)[t.val]?.any BeamcProofs.SsaSym.W.isValueNode = true := by
          simp only [BeamcProofs.CertCheck.PathValBridge.wArena_getElem?, hnd2]
          simpa [h0] using hval
        cases hw2 : (wArena ar2)[t.val]? with
        | none => simp [hw2] at hval2
        | some wn =>
          rw [hw2] at hval2; simp only [Option.any_some] at hval2
          have := nnY2.left (wArena_prefix (List.prefix_refl _)) t.val wn (Nat.le_of_not_lt hge) hw2
          exact absurd this (by cases wn <;> simp [BeamcProofs.SsaSym.W.isValueNode] at hval2 ⊢)
    have hvalY : ∃ u, y.1.nodes.val[t.val]? = some (.Val u) := by
      rw [BeamcProofs.CertCheck.PathValBridge.wArena_getElem?] at hval
      have hlt_y' : t.val < y.1.nodes.val.length := by simpa [wArena] using hlt_y
      cases hy0 : y.1.nodes.val[t.val]? with
      | none => rw [List.getElem?_eq_none_iff] at hy0; omega
      | some nd =>
        have hndB := prefix_getElem? (preY.trans (pre1.trans bp.2.1.1.1)) hy0
        simp only [hndB, Option.map_some, Option.any_some] at hval
        cases nd <;> simp [ofExtracted, ofExtractedLeaf, decodeLeaf, BeamcProofs.SsaSym.W.isValueNode] at hval ⊢
        · exact ⟨_, rfl⟩
        · split at hval <;> [simp at hval; split at hval <;> [simp at hval; split at hval <;> simp at hval]]
    obtain ⟨u, huY⟩ := hvalY
    obtain ⟨_, _, _, -, E, ρ, φ, -, -, -, -, -, -, -, -, -, -, -, hP⟩ := coh
    have hvf := hP.2.known.1.2
    have htu : X.f.val_types.val[u.val]? = some .Term := by
      obtain ⟨st1, hfb, cs, rfl⟩ := bp.2.2.2.1
      have hsub_t := BeamcProofs.CertCheck.FinishBarrier.finishBarrier_terms_sub hfb t htB
      rcases hsub_t with hst_m | hnew_m
      · have hty_m : t ∈ y.2.1.terms.val := by rwa [← hterms]
        rcases hvf t hty_m with ⟨u', hu', htu'⟩ | ⟨hw_nd, -⟩
        · rw [huY] at hu'; cases hu'; exact htu'
        · exfalso
          exact absurd huY (by
            cases hw_nd with
            | _ => intro h; cases hw_nd <;> simp_all)
      · have htl := (BeamcProofs.CertCheck.BarTerms.barTerms_at bp
          (fun t' ht' => (BeamcProofs.CertCheck.BarTerms.termRes_at R gcG ht (.inl hr) t' ht').mono preY) resNodes t hnew_m).2
        rcases htl with ⟨k, hf⟩ | ⟨u', hu', htu'⟩
        · exfalso
          have := prefix_getElem? (preY.trans (pre1.trans bp.2.1.1.1)) huY
          rw [this] at hf; cases hf
        · have := prefix_getElem? (preY.trans (pre1.trans bp.2.1.1.1)) huY
          rw [this] at hu'; cases hu'; exact htu'
    exact BeamcProofs.CertCheck.BranchFactsOf.termLeaf_lane R gcG hA ht hr vo.1 lane huY htu hvn0

/-- **`BarTgt` at a call of an accepted path** for a barrier whose results have SSA type `ty`. -/
theorem barTgt_places_ty (gcG : GcGrows) {X : CutCtx World} {eC eC' : Nat → BitVec 64} {pin : EntryPin} {c : Nat}
    {cm : Usize → PathCm} {ma : Usize → PathMa} {pw : Usize → PathRets} {W : SegCalls} {σs : State World}
    {σt σt' : BeamcProofs.Sim.MachEv.State World} {pi ci : Usize} {ar0 : Arena} {w0 : U64} {tr : List (Nat × Nat)}
    (hA : Accepted X pi ci ar0 w0) (ct : PathTrace X pi ci tr) {i : Nat} (hlt : i + 1 < tr.length) {y : WState}
    {psT : certcheck_mach.path_check.P} {lits : certcheck_word.Lits} (ht : TgtAt X pi ci ar0 w0 i y psT lits)
    (hpc : pi.val < X.cert.cut.paths.val.length) (hsg : ci.val < X.segs.val.length)
    (hb : InvBody X eC pin c cm ma pw W σs σt pi ci ar0 w0 y psT)
    {ar ar2 : Arena} {st st2 : certcheck_mach.MState} {cur cur2 : certcheck_mach.Cursor}
    {ps' : certcheck_mach.path_check.P} {step op imm args}
    (hi : Iter X.segs.val[ci.val] (alloc.vec.Vec.deref X.cert.cut.paths.val[pi.val].g_arms) y
      (ar, st, cur, .Barrier step op imm args, false))
    (hte : certcheck_mach.path_check.tgt_event ar X.segs.val[ci.val] st psT cur (.Barrier step op imm args) =
      ok ((opt_verify.VALID, none), ar2, st2, ps', cur2)) (fa2 : Facts ar2) (uq2 : ValUniq ar2)
    (sia2 : InArena (ar2, st2)) {stp : opt_verify.seg.SymStep} {op' : U32} {imm' : alloc.vec.Vec U64}
    {args' : alloc.vec.Vec U32} {ro : alloc.vec.Vec opt_verify.seg.Loc}
    (hstp : X.segs.val[ci.val].steps.val[step.val]? = some stp) (hk : stp.kind = .Barrier op' imm' args' ro)
    (hcol' : certcheck_mach.barrier_collects op' = ok true)
    (noBsm : op' ≠ certcheck_mach.path_check.B_PRIM ∨ imm'.val[0]? ≠ some (UScalar.cast .U64 ssa.PRIM_BS_START_MATCH))
    {arC : Arena} (pre : arC.nodes.val <+: y.1.nodes.val)
    (chk : opt_verify.seg.check_segment arC X.segs.val[ci.val] = ok true) (s8 : Slots8 (alloc.vec.Vec.deref ro))
    (off : BeamcProofs.Sim.MachEv.OffInMem X.prog σt')
    (sees : (heapView X.arch X.prog σt').Sees X.prog.literals)
    (memOpen : (ma pi ar0 w0).Opens st2.epoch.val σt'.m.mem (heapView X.arch X.prog σt'))
    {RR : Arena → U64 → Nat → Reads}
    {H : Nat → BeamcProofs.Sim.HeapView} (pwE : pw pi ar0 w0 = pwOf X RR H ci pi ar0 w0)
    (hRR : RR ar0 w0 (i + 1) =
      Reads.ofState (seen X W ci σt' (ar2, st2, cur2, certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true)).m)
    (hH : H (i + 1) = heapView X.arch X.prog σt') {Ret : Place → Prop}
    {ty : BeamcCore.Opt.ssa.ValType}
    (onlyR : OnlyPlaces (wArena ar) Ret stp.writes.val)
    (cxE : ∀ p, Ret p → p.word pin.ctx (RR ar0 w0 (i + 1)) = wordAt X (RR ar0 w0 (i + 1)) p)
    (retW : ∀ p, Ret p →
      ((∃ v, LaneRepr (heapView X.arch X.prog σt') .Term (wordAt X (RR ar0 w0 (i + 1)) p) v) ∧
        ∀ bar, ps'.bars.val[psT.bars.val.length]? = some bar → ∀ r ∈ bar.results.val, ∀ u,
          ar.nodes.val[r.val]? = some (.Val u) → X.f.val_types.val[u.val]? = some .Term) ∨
      (wordAt X (RR ar0 w0 (i + 1)) p = BeamcProofs.Sim.MachEv.theNonValue ∧ ResNamed ar psT ps' step ∧
        ¬ (op = certcheck_mach.path_check.B_PRIM ∧ imm.val[0]? = some 11#u64)) ∨
      (∃ b : Bool, wordAt X (RR ar0 w0 (i + 1)) p = (if b then 1 else 0) ∧ ResNamed ar psT ps' step ∧
        ∀ bar, ps'.bars.val[psT.bars.val.length]? = some bar → ∀ r ∈ bar.results.val, ∀ u,
          ar.nodes.val[r.val]? = some (.Val u) → Has (wArena ar2) st2 p r.val →
            X.f.val_types.val[u.val]? = some .Bool))
    (memNamed : ∀ off, Ret (.ctx off) → ResNamed ar psT ps' step)
    (resTy : ∀ bar, ps'.bars.val[psT.bars.val.length]? = some bar → ∀ r ∈ bar.results.val, ∀ u,
      ar.nodes.val[r.val]? = some (.Val u) →
        X.f.val_types.val[u.val]? = some .Term ∨ X.f.val_types.val[u.val]? = some .Bool)
    (noF : ∀ e ∈ psT.bar_res.val, e.1 = step → ∀ t ∈ e.2.val, ∀ j, ar.nodes.val[t.val]? ≠ some (.Fresh j))
    (mach : ∀ Zn npin, ZonesIn X.mabi σt Zn → ∃ Zn', BarMach X σt σt' (Reads.ofState (seen X W ci σt y).m)
      (Reads.ofState (seen X W ci σt' (ar2, st2, cur2, certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true)).m) eC'
      (CutEnvV X eC pin (ma pi ar0 w0) Zn npin y psT) (alloc.vec.Vec.deref ro) stp ar st st2 Zn Zn') :
    BarTgt (ValOf X c σs (heapView X.arch X.prog σt) pi ci ar0 w0 (pw pi ar0 w0) y psT) X eC eC' pin W ci (cm pi ar0 w0)
      (ma pi ar0 w0) σt σt' X.segs.val[ci.val] y
      (ar2, st2, cur2, certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true) ar st cur step psT ps' := by
  obtain ⟨_, _, _, coh0, -, -, -, ⟨pf0, al0⟩, -⟩ := hb
  intro Zn vn npin vo coh hz
  rw [pwE] at vo
  obtain ⟨Zn', M⟩ := mach Zn npin hz
  rw [hRR] at retW cxE
  obtain ⟨fz, mv, h, haspF⟩ := barPrem_walk_ty gcG hA ct hlt ht hpc hsg hi hte fa2 uq2 sia2 hstp hk hcol' noBsm pre chk s8 off sees memOpen
    (BeamcProofs.CertCheck.SlotRun.seen_mem X W ci σt'
      (ar2, st2, cur2, certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true))
    hRR hH (ty := ty) onlyR cxE (fun p hp => by
      rcases retW p hp with h | h | h
      · exact .inl h
      · exact .inr (.inl h)
      · exact .inr (.inr (.inl h))) memNamed resTy (.inl noF) coh0.1 pf0 al0 vo coh M
  have hnnc : ¬ BeamcProofs.CertCheck.MovedWords.isNcBar ps' st2.epoch.val := by
    rintro ⟨_, b, hb, hbe, hbf⟩
    obtain ⟨a1, b1, c1, w1, ar3, st0, stM0, env, rd, ar4, br, bf, trs, sp0, ar4s, st2s, ps0, al,
      -, -, -, -, -, -, -, hasp0, hwr⟩ := ht
    have hblt := walkRun_bars_lt (Reads.ofState σt.m)
      (fun _ h0 => by
        obtain ⟨-, -, -, ⟨ws0, hps0⟩⟩ := BeamcProofs.CertCheck.CutWalk.apply_src_projs_fields hasp0
        rw [hps0] at h0; cases h0) hwr
      (.inl (BeamcProofs.RouteB.Checker.Walk.iter_running hi))
    have hss := BeamcProofs.CertCheck.CallMove.stop_sstep (Reads.ofState (seen X W ci σt y).m) hi
    have hep : st.epoch = y.2.1.epoch := hss.1.2.2.2.2.1
    have hcol : certcheck_mach.barrier_collects op = ok true := by
      rw [← BeamcProofs.CertCheck.CutEndLabel.barrierEv_op hi hstp hk]
      exact hcol'
    have hbars_eq : ∃ bar, bar.epoch = st.epoch ∧ bar.op = op ∧ ps'.bars.val = psT.bars.val ++ [bar] := by
      cases BeamcProofs.CertCheck.WalkRecord.tgt_event_rec (Reads.ofState σt.m) hte with
      | same _ hnb _ _ => exact absurd rfl (hnb _ _ _ _)
      | lit _ _ _ _ hnb _ _ _ _ _ _ => exact absurd rfl (hnb _ _ _ _)
      | barrier _ _ _ _ _ _ _ _ hbars _ _ _ =>
        exact ⟨_, rfl, rfl, hbars⟩
    obtain ⟨bar, hbep, hbop, hbars⟩ := hbars_eq
    rw [hbars] at hb
    rcases List.mem_append.mp hb with h1 | h2
    · have hlt' := hblt b h1
      have hsucc : st2.epoch.val = st.epoch.val + 1 := by
        obtain ⟨vals, ar1, res, terms, arB, stB, psMid, psAsp, bp, -, hasp⟩ :=
          BeamcProofs.CertCheck.EventBarrier.barParts_of hte
        obtain ⟨-, -, ⟨_, _, _, hst2A⟩, -⟩ := BeamcProofs.CertCheck.CutWalk.apply_src_projs_fields hasp
        obtain ⟨st1, hf, cs, hcs⟩ := bp.2.2.2.1
        rw [hst2A]; dsimp only
        rw [hcs]; dsimp only
        exact BeamcProofs.CertCheck.WalkEpoch.finishBarrier_epoch (Reads.ofState σt.m) hf
      rw [hsucc, hep] at hbe
      omega
    · simp only [List.mem_singleton] at h2; subst h2
      rw [hbop, hcol] at hbf
      exact Bool.noConfusion (Result.ok_injective hbf)
  exact ⟨Zn', fz, mv, .inl ⟨h, haspF, hnnc⟩, M.zones⟩

/-- **`BarTgt` at a call of an accepted path, from the machine's half** (BAR-TGT, the checker's half): the call
returns in the places `Ret`. -/
private theorem not_isNcBar_of_collects {X : CutCtx World} {pi ci : Usize} {ar0 : Arena} {w0 : U64}
    {i : Nat} {y : WState} {psT ps' : certcheck_mach.path_check.P} {lits : certcheck_word.Lits}
    {ar ar2 : Arena} {st st2 : certcheck_mach.MState} {cur cur2 : certcheck_mach.Cursor}
    {step op imm args} {σt : BeamcProofs.Sim.MachEv.State World} {W : SegCalls}
    {stp : opt_verify.seg.SymStep} {op' : U32} {imm' : alloc.vec.Vec U64}
    {args' : alloc.vec.Vec U32} {ro : alloc.vec.Vec opt_verify.seg.Loc}
    (ht : TgtAt X pi ci ar0 w0 i y psT lits)
    (hpc : pi.val < X.cert.cut.paths.val.length) (hsg : ci.val < X.segs.val.length)
    (hi : Iter X.segs.val[ci.val] (alloc.vec.Vec.deref X.cert.cut.paths.val[pi.val].g_arms) y
      (ar, st, cur, .Barrier step op imm args, false))
    (hte : certcheck_mach.path_check.tgt_event ar X.segs.val[ci.val] st psT cur (.Barrier step op imm args) =
      ok ((opt_verify.VALID, none), ar2, st2, ps', cur2))
    (hstp : X.segs.val[ci.val].steps.val[step.val]? = some stp) (hk : stp.kind = .Barrier op' imm' args' ro)
    (hcol' : certcheck_mach.barrier_collects op' = ok true) :
    ¬ BeamcProofs.CertCheck.MovedWords.isNcBar ps' st2.epoch.val := by
  rintro ⟨_, b, hb, hbe, hbf⟩
  unfold TgtAt at ht
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hasp, hwr⟩ := ht
  obtain ⟨-, -, -, ⟨_, hps⟩⟩ := BeamcProofs.CertCheck.CutWalk.apply_src_projs_fields hasp
  have hblt := walkRun_bars_lt (Reads.ofState σt.m) (fun _ h0 => by simp [startP, hps] at h0) hwr
    (.inl (BeamcProofs.RouteB.Checker.Walk.iter_running hi))
  have hss := BeamcProofs.CertCheck.CallMove.stop_sstep (Reads.ofState (seen X W ci σt y).m) hi
  have hep : st.epoch = y.2.1.epoch := hss.1.2.2.2.2.1
  have hcol : certcheck_mach.barrier_collects op = ok true := by
    rw [← BeamcProofs.CertCheck.CutEndLabel.barrierEv_op hi hstp hk]
    exact hcol'
  have hbars_eq : ∃ bar, bar.epoch = st.epoch ∧ bar.op = op ∧ ps'.bars.val = psT.bars.val ++ [bar] := by
    cases BeamcProofs.CertCheck.WalkRecord.tgt_event_rec (Reads.ofState σt.m) hte with
    | same _ hnb _ _ => exact absurd rfl (hnb _ _ _ _)
    | lit _ _ _ _ hnb _ _ _ _ _ _ => exact absurd rfl (hnb _ _ _ _)
    | barrier _ _ _ _ _ _ _ _ hbars _ _ _ => exact ⟨_, rfl, rfl, hbars⟩
  obtain ⟨bar, hbep, hbop, hbars⟩ := hbars_eq
  rw [hbars] at hb
  rcases List.mem_append.mp hb with h1 | h2
  · have hlt' := hblt b h1
    have hsucc : st2.epoch.val = st.epoch.val + 1 := by
      obtain ⟨vals, ar1, res, terms, arB, stB, psMid, psAsp, bp, -, hasp⟩ :=
        BeamcProofs.CertCheck.EventBarrier.barParts_of hte
      obtain ⟨-, -, ⟨_, _, _, hst2A⟩, -⟩ := BeamcProofs.CertCheck.CutWalk.apply_src_projs_fields hasp
      obtain ⟨st1, hfin, cs, rfl⟩ := bp.2.2.2.1
      rw [hst2A]; dsimp only
      exact BeamcProofs.CertCheck.WalkEpoch.finishBarrier_epoch (Reads.ofState σt.m) hfin
    rw [hsucc, hep] at hbe
    omega
  · simp only [List.mem_singleton] at h2; subst h2
    rw [hbop, hcol] at hbf
    exact Bool.noConfusion (Result.ok_injective hbf)

theorem barTgt_places (gcG : GcGrows) {X : CutCtx World} {eC eC' : Nat → BitVec 64} {pin : EntryPin} {c : Nat}
    {cm : Usize → PathCm} {ma : Usize → PathMa} {pw : Usize → PathRets} {W : SegCalls} {σs : State World}
    {σt σt' : BeamcProofs.Sim.MachEv.State World} {pi ci : Usize} {ar0 : Arena} {w0 : U64} {tr : List (Nat × Nat)}
    (hA : Accepted X pi ci ar0 w0) (ct : PathTrace X pi ci tr) {i : Nat} (hlt : i + 1 < tr.length) {y : WState}
    {psT : certcheck_mach.path_check.P} {lits : certcheck_word.Lits} (ht : TgtAt X pi ci ar0 w0 i y psT lits)
    (hpc : pi.val < X.cert.cut.paths.val.length) (hsg : ci.val < X.segs.val.length)
    (hb : InvBody X eC pin c cm ma pw W σs σt pi ci ar0 w0 y psT)
    {ar ar2 : Arena} {st st2 : certcheck_mach.MState} {cur cur2 : certcheck_mach.Cursor}
    {ps' : certcheck_mach.path_check.P} {step op imm args}
    (hi : Iter X.segs.val[ci.val] (alloc.vec.Vec.deref X.cert.cut.paths.val[pi.val].g_arms) y
      (ar, st, cur, .Barrier step op imm args, false))
    (hte : certcheck_mach.path_check.tgt_event ar X.segs.val[ci.val] st psT cur (.Barrier step op imm args) =
      ok ((opt_verify.VALID, none), ar2, st2, ps', cur2)) (fa2 : Facts ar2) (uq2 : ValUniq ar2)
    (sia2 : InArena (ar2, st2)) {stp : opt_verify.seg.SymStep} {op' : U32} {imm' : alloc.vec.Vec U64}
    {args' : alloc.vec.Vec U32} {ro : alloc.vec.Vec opt_verify.seg.Loc}
    (hstp : X.segs.val[ci.val].steps.val[step.val]? = some stp) (hk : stp.kind = .Barrier op' imm' args' ro)
    (hcol' : certcheck_mach.barrier_collects op' = ok true)
    (noBsm : op' ≠ certcheck_mach.path_check.B_PRIM ∨ imm'.val[0]? ≠ some (UScalar.cast .U64 ssa.PRIM_BS_START_MATCH))
    {arC : Arena} (pre : arC.nodes.val <+: y.1.nodes.val)
    (chk : opt_verify.seg.check_segment arC X.segs.val[ci.val] = ok true) (s8 : Slots8 (alloc.vec.Vec.deref ro))
    (off : BeamcProofs.Sim.MachEv.OffInMem X.prog σt')
    (sees : (heapView X.arch X.prog σt').Sees X.prog.literals)
    (memOpen : (ma pi ar0 w0).Opens st2.epoch.val σt'.m.mem (heapView X.arch X.prog σt'))
    {RR : Arena → U64 → Nat → Reads}
    {H : Nat → BeamcProofs.Sim.HeapView} (pwE : pw pi ar0 w0 = pwOf X RR H ci pi ar0 w0)
    (hRR : RR ar0 w0 (i + 1) =
      Reads.ofState (seen X W ci σt' (ar2, st2, cur2, certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true)).m)
    (hH : H (i + 1) = heapView X.arch X.prog σt') {Ret : Place → Prop}
    (onlyR : OnlyPlaces (wArena ar) Ret stp.writes.val)
    (cxE : ∀ p, Ret p → p.word pin.ctx (RR ar0 w0 (i + 1)) = wordAt X (RR ar0 w0 (i + 1)) p)
    (retW : ∀ p, Ret p →
      ((∃ v, LaneRepr (heapView X.arch X.prog σt') .Term (wordAt X (RR ar0 w0 (i + 1)) p) v) ∧
        ∀ bar, ps'.bars.val[psT.bars.val.length]? = some bar → ∀ r ∈ bar.results.val, ∀ u,
          ar.nodes.val[r.val]? = some (.Val u) → X.f.val_types.val[u.val]? = some .Term) ∨
      (wordAt X (RR ar0 w0 (i + 1)) p = BeamcProofs.Sim.MachEv.theNonValue ∧ ResNamed ar psT ps' step ∧
        ¬ (op = certcheck_mach.path_check.B_PRIM ∧ imm.val[0]? = some 11#u64)) ∨
      (∃ b : Bool, wordAt X (RR ar0 w0 (i + 1)) p = (if b then 1 else 0) ∧ ResNamed ar psT ps' step ∧
        ∀ bar, ps'.bars.val[psT.bars.val.length]? = some bar → ∀ r ∈ bar.results.val, ∀ u,
          ar.nodes.val[r.val]? = some (.Val u) → Has (wArena ar2) st2 p r.val →
            X.f.val_types.val[u.val]? = some .Bool))
    (memNamed : ∀ off, Ret (.ctx off) → ResNamed ar psT ps' step)
    (resTy : ∀ bar, ps'.bars.val[psT.bars.val.length]? = some bar → ∀ r ∈ bar.results.val, ∀ u,
      ar.nodes.val[r.val]? = some (.Val u) →
        X.f.val_types.val[u.val]? = some .Term ∨ X.f.val_types.val[u.val]? = some .Bool)
    (noF : ∀ e ∈ psT.bar_res.val, e.1 = step → ∀ t ∈ e.2.val, ∀ j, ar.nodes.val[t.val]? ≠ some (.Fresh j))
    (mach : ∀ Zn npin, ZonesIn X.mabi σt Zn → ∃ Zn', BarMach X σt σt' (Reads.ofState (seen X W ci σt y).m)
      (Reads.ofState (seen X W ci σt' (ar2, st2, cur2, certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true)).m) eC'
      (CutEnvV X eC pin (ma pi ar0 w0) Zn npin y psT) (alloc.vec.Vec.deref ro) stp ar st st2 Zn Zn') :
    BarTgt (ValOf X c σs (heapView X.arch X.prog σt) pi ci ar0 w0 (pw pi ar0 w0) y psT) X eC eC' pin W ci (cm pi ar0 w0)
      (ma pi ar0 w0) σt σt' X.segs.val[ci.val] y
      (ar2, st2, cur2, certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true) ar st cur step psT ps' := by
  obtain ⟨_, _, _, coh0, -, -, -, ⟨pf0, al0⟩, -⟩ := hb
  intro Zn vn npin vo coh hz
  rw [pwE] at vo
  obtain ⟨Zn', M⟩ := mach Zn npin hz
  rw [hRR] at retW cxE
  obtain ⟨fz, mv, h, haspF⟩ := barPrem_walk_ty (ty := .Term) (npin := npin) gcG hA ct hlt ht hpc hsg hi hte fa2 uq2 sia2 hstp hk hcol' noBsm pre chk s8 off sees memOpen
    (BeamcProofs.CertCheck.SlotRun.seen_mem X W ci σt'
      (ar2, st2, cur2, certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true))
    hRR hH onlyR cxE (fun p hp => by
      rcases retW p hp with h | h | h
      · exact .inl h
      · exact .inr (.inl h)
      · exact .inr (.inr (.inl h))) memNamed resTy (.inl noF) coh0.1 pf0 al0 vo coh M
  exact ⟨Zn', fz, mv, .inl ⟨h, haspF, not_isNcBar_of_collects (σt := σt) (W := W) ht hpc hsg hi hte hstp hk hcol'⟩, M.zones⟩

/-- `barTgt_places` for a branch-only `MapGetElements { fail: Some(_) }` whose paired `vals[0]` is an old `.Fresh`
flag node (pinned to `R'.reg flagReg`). -/
theorem barTgt_places_mapGet (gcG : GcGrows) {X : CutCtx World} {eC eC' : Nat → BitVec 64} {pin : EntryPin} {c : Nat}
    {cm : Usize → PathCm} {ma : Usize → PathMa} {pw : Usize → PathRets} {W : SegCalls} {σs : State World}
    {σt σt' : BeamcProofs.Sim.MachEv.State World} {pi ci : Usize} {ar0 : Arena} {w0 : U64} {tr : List (Nat × Nat)}
    (hA : Accepted X pi ci ar0 w0) (ct : PathTrace X pi ci tr) {i : Nat} (hlt : i + 1 < tr.length) {y : WState}
    {psT : certcheck_mach.path_check.P} {lits : certcheck_word.Lits} (ht : TgtAt X pi ci ar0 w0 i y psT lits)
    (hpc : pi.val < X.cert.cut.paths.val.length) (hsg : ci.val < X.segs.val.length)
    (hb : InvBody X eC pin c cm ma pw W σs σt pi ci ar0 w0 y psT)
    {ar ar2 : Arena} {st st2 : certcheck_mach.MState} {cur cur2 : certcheck_mach.Cursor}
    {ps' : certcheck_mach.path_check.P} {step op imm args}
    (hi : Iter X.segs.val[ci.val] (alloc.vec.Vec.deref X.cert.cut.paths.val[pi.val].g_arms) y
      (ar, st, cur, .Barrier step op imm args, false))
    (hte : certcheck_mach.path_check.tgt_event ar X.segs.val[ci.val] st psT cur (.Barrier step op imm args) =
      ok ((opt_verify.VALID, none), ar2, st2, ps', cur2)) (fa2 : Facts ar2) (uq2 : ValUniq ar2)
    (sia2 : InArena (ar2, st2)) {stp : opt_verify.seg.SymStep} {op' : U32} {imm' : alloc.vec.Vec U64}
    {args' : alloc.vec.Vec U32} {ro : alloc.vec.Vec opt_verify.seg.Loc}
    (hstp : X.segs.val[ci.val].steps.val[step.val]? = some stp) (hk : stp.kind = .Barrier op' imm' args' ro)
    (hcol' : certcheck_mach.barrier_collects op' = ok true)
    (noBsm : op' ≠ certcheck_mach.path_check.B_PRIM ∨ imm'.val[0]? ≠ some (UScalar.cast .U64 ssa.PRIM_BS_START_MATCH))
    {arC : Arena} (pre : arC.nodes.val <+: y.1.nodes.val)
    (chk : opt_verify.seg.check_segment arC X.segs.val[ci.val] = ok true) (s8 : Slots8 (alloc.vec.Vec.deref ro))
    (off : BeamcProofs.Sim.MachEv.OffInMem X.prog σt')
    (sees : (heapView X.arch X.prog σt').Sees X.prog.literals)
    (memOpen : Openings.Opens (ma pi ar0 w0) st2.epoch.val σt'.m.mem (heapView X.arch X.prog σt')) {RR : Arena → U64 → Nat → Reads}
    {H : Nat → BeamcProofs.Sim.HeapView} (pwE : pw pi ar0 w0 = pwOf X RR H ci pi ar0 w0)
    (hRR : RR ar0 w0 (i + 1) =
      Reads.ofState (seen X W ci σt' (ar2, st2, cur2, certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true)).m)
    (hH : H (i + 1) = heapView X.arch X.prog σt') {Ret : Place → Prop}
    (onlyR : OnlyPlaces (wArena ar) Ret stp.writes.val)
    (cxE : ∀ p, Ret p → p.word pin.ctx (RR ar0 w0 (i + 1)) = wordAt X (RR ar0 w0 (i + 1)) p)
    (retW : ∀ p, Ret p →
      ((∃ v, LaneRepr (heapView X.arch X.prog σt') .Term (wordAt X (RR ar0 w0 (i + 1)) p) v) ∧
        ∀ bar, ps'.bars.val[psT.bars.val.length]? = some bar → ∀ r ∈ bar.results.val, ∀ u,
          ar.nodes.val[r.val]? = some (.Val u) → X.f.val_types.val[u.val]? = some .Term) ∨
      (wordAt X (RR ar0 w0 (i + 1)) p = BeamcProofs.Sim.MachEv.theNonValue ∧ ResNamed ar psT ps' step ∧
        ¬ (op = certcheck_mach.path_check.B_PRIM ∧ imm.val[0]? = some 11#u64)) ∨
      (∃ b : Bool, wordAt X (RR ar0 w0 (i + 1)) p = (if b then 1 else 0) ∧ ResNamed ar psT ps' step ∧
        ∀ bar, ps'.bars.val[psT.bars.val.length]? = some bar → ∀ r ∈ bar.results.val, ∀ u,
          ar.nodes.val[r.val]? = some (.Val u) → Has (wArena ar2) st2 p r.val →
            X.f.val_types.val[u.val]? = some .Bool) ∨
      (∃ (flag flagReg : U32),
        ((∃ kf, (wArena ar)[flag.val]? = some (.Fresh kf)) ∨ (∃ e ∈ psT.bar_res.val, e.1 = step)) ∧
        (∀ bar, ps'.bars.val[psT.bars.val.length]? = some bar →
          bar.op = certcheck_mach.path_check.B_PRIM ∧ bar.imm.val[0]? = some 11#u64 ∧
          bar.results.val[0]? = some flag) ∧
        (∀ q, Has (wArena ar2) st2 q flag.val → q = .reg flagReg.val) ∧
        wordAt X (RR ar0 w0 (i + 1)) (.reg flagReg.val) = 0 ∧
        p ≠ .reg flagReg.val))
    (memNamed : ∀ off, Ret (.ctx off) → ResNamed ar psT ps' step)
    (resTy : ∀ bar, ps'.bars.val[psT.bars.val.length]? = some bar → ∀ r ∈ bar.results.val, ∀ u,
      ar.nodes.val[r.val]? = some (.Val u) →
        X.f.val_types.val[u.val]? = some .Term ∨ X.f.val_types.val[u.val]? = some .Bool)
    (mapGet : ∀ npin, ∃ (flag flagReg : U32),
        MapGetFlag ar st psT step psT.lits npin flag ∧
        (∀ bar, ps'.bars.val[psT.bars.val.length]? = some bar →
          ∀ y ∈ bar.results.val, (∃ k, ar.nodes.val[y.val]? = some (.Val k)) ∨ y = flag) ∧
        (∀ p, Has (wArena ar2) st2 p flag.val → p = .reg flagReg.val) ∧
        (∀ bar, ps'.bars.val[psT.bars.val.length]? = some bar →
          bar.op = certcheck_mach.path_check.B_PRIM ∧ bar.imm.val[0]? = some 11#u64) ∧
        RegHolds st2 flagReg flag.val)
    (mach : ∀ Zn npin, ZonesIn X.mabi σt Zn → ∃ Zn', BarMach X σt σt' (Reads.ofState (seen X W ci σt y).m)
      (Reads.ofState (seen X W ci σt' (ar2, st2, cur2, certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true)).m) eC'
      (CutEnvV X eC pin (ma pi ar0 w0) Zn npin y psT) (alloc.vec.Vec.deref ro) stp ar st st2 Zn Zn') :
    BarTgt (ValOf X c σs (heapView X.arch X.prog σt) pi ci ar0 w0 (pw pi ar0 w0) y psT) X eC eC' pin W ci (cm pi ar0 w0)
      (ma pi ar0 w0) σt σt' X.segs.val[ci.val] y
      (ar2, st2, cur2, certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true) ar st cur step psT ps' := by
  obtain ⟨_, _, _, coh0, -, -, -, ⟨pf0, al0⟩, -⟩ := hb
  intro Zn vn npin vo coh hz
  rw [pwE] at vo
  obtain ⟨Zn', M⟩ := mach Zn npin hz
  rw [hRR] at retW cxE
  obtain ⟨fz, mv, h, haspF⟩ := barPrem_walk_ty (ty := .Term) (npin := npin) gcG hA ct hlt ht hpc hsg hi hte fa2 uq2 sia2 hstp hk hcol' noBsm pre chk s8 off sees memOpen
    (BeamcProofs.CertCheck.SlotRun.seen_mem X W ci σt'
      (ar2, st2, cur2, certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true))
    hRR hH onlyR cxE (fun p hp => by
      rcases retW p hp with h | h | h | ⟨fl, flR, hw, h4⟩
      · exact .inl h
      · exact .inr (.inl h)
      · exact .inr (.inr (.inl h))
      · exact .inr (.inr (.inr ⟨fl, flR, hw, h4⟩))) memNamed resTy (.inr (mapGet npin)) coh0.1 pf0 al0 vo coh M
  exact ⟨Zn', fz, mv, .inl ⟨h, haspF, not_isNcBar_of_collects (σt := σt) (W := W) ht hpc hsg hi hte hstp hk hcol'⟩, M.zones⟩

/-- `barTgt_places` for a branch-only `MapGetElements { fail: Some(_) }` whose paired `bar_res`
entry is empty (`e.2.val = []`, i.e., `takes = true` in `prim_bo_row`). Every result node is newly
allocated `.Fresh` in `ar2`, so `retW`'s 4th disjunct only needs `∃ e ∈ psT.bar_res.val, e.1 = step`. -/
theorem barTgt_places_mapGet_empty (gcG : GcGrows) {X : CutCtx World} {eC eC' : Nat → BitVec 64} {pin : EntryPin} {c : Nat}
    {cm : Usize → PathCm} {ma : Usize → PathMa} {pw : Usize → PathRets} {W : SegCalls} {σs : State World}
    {σt σt' : BeamcProofs.Sim.MachEv.State World} {pi ci : Usize} {ar0 : Arena} {w0 : U64} {tr : List (Nat × Nat)}
    (hA : Accepted X pi ci ar0 w0) (ct : PathTrace X pi ci tr) {i : Nat} (hlt : i + 1 < tr.length) {y : WState}
    {psT : certcheck_mach.path_check.P} {lits : certcheck_word.Lits} (ht : TgtAt X pi ci ar0 w0 i y psT lits)
    (hpc : pi.val < X.cert.cut.paths.val.length) (hsg : ci.val < X.segs.val.length)
    (hb : InvBody X eC pin c cm ma pw W σs σt pi ci ar0 w0 y psT)
    {ar ar2 : Arena} {st st2 : certcheck_mach.MState} {cur cur2 : certcheck_mach.Cursor}
    {ps' : certcheck_mach.path_check.P} {step op imm args}
    (hi : Iter X.segs.val[ci.val] (alloc.vec.Vec.deref X.cert.cut.paths.val[pi.val].g_arms) y
      (ar, st, cur, .Barrier step op imm args, false))
    (hte : certcheck_mach.path_check.tgt_event ar X.segs.val[ci.val] st psT cur (.Barrier step op imm args) =
      ok ((opt_verify.VALID, none), ar2, st2, ps', cur2)) (fa2 : Facts ar2) (uq2 : ValUniq ar2)
    (sia2 : InArena (ar2, st2)) {stp : opt_verify.seg.SymStep} {op' : U32} {imm' : alloc.vec.Vec U64}
    {args' : alloc.vec.Vec U32} {ro : alloc.vec.Vec opt_verify.seg.Loc}
    (hstp : X.segs.val[ci.val].steps.val[step.val]? = some stp) (hk : stp.kind = .Barrier op' imm' args' ro)
    (hcol' : certcheck_mach.barrier_collects op' = ok true)
    (noBsm : op' ≠ certcheck_mach.path_check.B_PRIM ∨ imm'.val[0]? ≠ some (UScalar.cast .U64 ssa.PRIM_BS_START_MATCH))
    {arC : Arena} (pre : arC.nodes.val <+: y.1.nodes.val)
    (chk : opt_verify.seg.check_segment arC X.segs.val[ci.val] = ok true) (s8 : Slots8 (alloc.vec.Vec.deref ro))
    (off : BeamcProofs.Sim.MachEv.OffInMem X.prog σt')
    (sees : (heapView X.arch X.prog σt').Sees X.prog.literals)
    (memOpen : (ma pi ar0 w0).Opens st2.epoch.val σt'.m.mem (heapView X.arch X.prog σt'))
    {RR : Arena → U64 → Nat → Reads}
    {H : Nat → BeamcProofs.Sim.HeapView} (pwE : pw pi ar0 w0 = pwOf X RR H ci pi ar0 w0)
    (hRR : RR ar0 w0 (i + 1) =
      Reads.ofState (seen X W ci σt' (ar2, st2, cur2, certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true)).m)
    (hH : H (i + 1) = heapView X.arch X.prog σt') {Ret : Place → Prop}
    (onlyR : OnlyPlaces (wArena ar) Ret stp.writes.val)
    (cxE : ∀ p, Ret p → p.word pin.ctx (RR ar0 w0 (i + 1)) = wordAt X (RR ar0 w0 (i + 1)) p)
    (retW : ∀ p, Ret p →
      ((∃ v, LaneRepr (heapView X.arch X.prog σt') .Term (wordAt X (RR ar0 w0 (i + 1)) p) v) ∧
        ∀ bar, ps'.bars.val[psT.bars.val.length]? = some bar → ∀ r ∈ bar.results.val, ∀ u,
          ar.nodes.val[r.val]? = some (.Val u) → X.f.val_types.val[u.val]? = some .Term) ∨
      (wordAt X (RR ar0 w0 (i + 1)) p = BeamcProofs.Sim.MachEv.theNonValue ∧ ResNamed ar psT ps' step ∧
        ¬ (op = certcheck_mach.path_check.B_PRIM ∧ imm.val[0]? = some 11#u64)) ∨
      (∃ b : Bool, wordAt X (RR ar0 w0 (i + 1)) p = (if b then 1 else 0) ∧ ResNamed ar psT ps' step ∧
        ∀ bar, ps'.bars.val[psT.bars.val.length]? = some bar → ∀ r ∈ bar.results.val, ∀ u,
          ar.nodes.val[r.val]? = some (.Val u) → Has (wArena ar2) st2 p r.val →
            X.f.val_types.val[u.val]? = some .Bool) ∨
      (∃ (flag flagReg : U32),
        (∃ e ∈ psT.bar_res.val, e.1 = step) ∧
        (∀ bar, ps'.bars.val[psT.bars.val.length]? = some bar →
          bar.op = certcheck_mach.path_check.B_PRIM ∧ bar.imm.val[0]? = some 11#u64 ∧
          bar.results.val[0]? = some flag) ∧
        (∀ q, Has (wArena ar2) st2 q flag.val → q = .reg flagReg.val) ∧
        wordAt X (RR ar0 w0 (i + 1)) (.reg flagReg.val) = 0 ∧
        p ≠ .reg flagReg.val))
    (memNamed : ∀ off, Ret (.ctx off) → ResNamed ar psT ps' step)
    (resTy : ∀ bar, ps'.bars.val[psT.bars.val.length]? = some bar → ∀ r ∈ bar.results.val, ∀ u,
      ar.nodes.val[r.val]? = some (.Val u) →
        X.f.val_types.val[u.val]? = some .Term ∨ X.f.val_types.val[u.val]? = some .Bool)
    (noF : ∀ e ∈ psT.bar_res.val, e.1 = step → ∀ t ∈ e.2.val, ∀ j, ar.nodes.val[t.val]? ≠ some (.Fresh j))
    (mach : ∀ Zn npin, ZonesIn X.mabi σt Zn → ∃ Zn', BarMach X σt σt' (Reads.ofState (seen X W ci σt y).m)
      (Reads.ofState (seen X W ci σt' (ar2, st2, cur2, certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true)).m) eC'
      (CutEnvV X eC pin (ma pi ar0 w0) Zn npin y psT) (alloc.vec.Vec.deref ro) stp ar st st2 Zn Zn') :
    BarTgt (ValOf X c σs (heapView X.arch X.prog σt) pi ci ar0 w0 (pw pi ar0 w0) y psT) X eC eC' pin W ci (cm pi ar0 w0)
      (ma pi ar0 w0) σt σt' X.segs.val[ci.val] y
      (ar2, st2, cur2, certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true) ar st cur step psT ps' := by
  obtain ⟨_, _, _, coh0, -, -, -, ⟨pf0, al0⟩, -⟩ := hb
  intro Zn vn npin vo coh hz
  rw [pwE] at vo
  obtain ⟨Zn', M⟩ := mach Zn npin hz
  rw [hRR] at retW cxE
  obtain ⟨fz, mv, h, haspF⟩ := barPrem_walk_ty (ty := .Term) (npin := npin) gcG hA ct hlt ht hpc hsg hi hte fa2 uq2 sia2 hstp hk hcol' noBsm pre chk s8 off sees memOpen
    (BeamcProofs.CertCheck.SlotRun.seen_mem X W ci σt'
      (ar2, st2, cur2, certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true))
    hRR hH onlyR cxE (fun p hp => by
      rcases retW p hp with h | h | h | ⟨fl, flR, hw, h4⟩
      · exact .inl h
      · exact .inr (.inl h)
      · exact .inr (.inr (.inl h))
      · exact .inr (.inr (.inr ⟨fl, flR, .inr hw, h4⟩))) memNamed resTy (.inl noF) coh0.1 pf0 al0 vo coh M
  exact ⟨Zn', fz, mv, .inl ⟨h, haspF, not_isNcBar_of_collects (σt := σt) (W := W) ht hpc hsg hi hte hstp hk hcol'⟩, M.zones⟩

/-- `barTgt_places` at a call that returns in the registers `rets`. -/
theorem barTgt_walk (gcG : GcGrows) {X : CutCtx World} {eC eC' : Nat → BitVec 64} {pin : EntryPin} {c : Nat}
    {cm : Usize → PathCm} {ma : Usize → PathMa} {pw : Usize → PathRets} {W : SegCalls} {σs : State World}
    {σt σt' : BeamcProofs.Sim.MachEv.State World} {pi ci : Usize} {ar0 : Arena} {w0 : U64} {tr : List (Nat × Nat)}
    (hA : Accepted X pi ci ar0 w0) (ct : PathTrace X pi ci tr) {i : Nat} (hlt : i + 1 < tr.length) {y : WState}
    {psT : certcheck_mach.path_check.P} {lits : certcheck_word.Lits} (ht : TgtAt X pi ci ar0 w0 i y psT lits)
    (hpc : pi.val < X.cert.cut.paths.val.length) (hsg : ci.val < X.segs.val.length)
    (hb : InvBody X eC pin c cm ma pw W σs σt pi ci ar0 w0 y psT)
    {ar ar2 : Arena} {st st2 : certcheck_mach.MState} {cur cur2 : certcheck_mach.Cursor}
    {ps' : certcheck_mach.path_check.P} {step op imm args}
    (hi : Iter X.segs.val[ci.val] (alloc.vec.Vec.deref X.cert.cut.paths.val[pi.val].g_arms) y
      (ar, st, cur, .Barrier step op imm args, false))
    (hte : certcheck_mach.path_check.tgt_event ar X.segs.val[ci.val] st psT cur (.Barrier step op imm args) =
      ok ((opt_verify.VALID, none), ar2, st2, ps', cur2)) (fa2 : Facts ar2) (uq2 : ValUniq ar2)
    (sia2 : InArena (ar2, st2)) {stp : opt_verify.seg.SymStep} {op' : U32} {imm' : alloc.vec.Vec U64}
    {args' : alloc.vec.Vec U32} {ro : alloc.vec.Vec opt_verify.seg.Loc}
    (hstp : X.segs.val[ci.val].steps.val[step.val]? = some stp) (hk : stp.kind = .Barrier op' imm' args' ro)
    (hcol' : certcheck_mach.barrier_collects op' = ok true)
    (noBsm : op' ≠ certcheck_mach.path_check.B_PRIM ∨ imm'.val[0]? ≠ some (UScalar.cast .U64 ssa.PRIM_BS_START_MATCH))
    {arC : Arena} (pre : arC.nodes.val <+: y.1.nodes.val)
    (chk : opt_verify.seg.check_segment arC X.segs.val[ci.val] = ok true) (s8 : Slots8 (alloc.vec.Vec.deref ro))
    (off : BeamcProofs.Sim.MachEv.OffInMem X.prog σt')
    (sees : (heapView X.arch X.prog σt').Sees X.prog.literals)
    (memOpen : (ma pi ar0 w0).Opens st2.epoch.val σt'.m.mem (heapView X.arch X.prog σt'))
    {RR : Arena → U64 → Nat → Reads}
    {H : Nat → BeamcProofs.Sim.HeapView} (pwE : pw pi ar0 w0 = pwOf X RR H ci pi ar0 w0)
    (hRR : RR ar0 w0 (i + 1) =
      Reads.ofState (seen X W ci σt' (ar2, st2, cur2, certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true)).m)
    (hH : H (i + 1) = heapView X.arch X.prog σt') {rets : List U32} (onlyR : OnlyRets rets stp.writes.val)
    (retW : ∀ q ∈ rets, (∃ v, LaneRepr (heapView X.arch X.prog σt') .Term ((RR ar0 w0 (i + 1)).reg q.val) v) ∨
      ((RR ar0 w0 (i + 1)).reg q.val = BeamcProofs.Sim.MachEv.theNonValue ∧ ResNamed ar psT ps' step ∧
        ¬ (op = certcheck_mach.path_check.B_PRIM ∧ imm.val[0]? = some 11#u64)))
    (resTy : ∀ bar, ps'.bars.val[psT.bars.val.length]? = some bar → ∀ r ∈ bar.results.val, ∀ u,
      ar.nodes.val[r.val]? = some (.Val u) → X.f.val_types.val[u.val]? = some .Term)
    (hnot11 : ∀ bar, ps'.bars.val[psT.bars.val.length]? = some bar →
      ¬ (bar.op = certcheck_mach.path_check.B_PRIM ∧ bar.imm.val[0]? = some 11#u64))
    (noF : ∀ e ∈ psT.bar_res.val, e.1 = step → ∀ t ∈ e.2.val, ∀ j, ar.nodes.val[t.val]? ≠ some (.Fresh j))
    (mach : ∀ Zn npin, ZonesIn X.mabi σt Zn → ∃ Zn', BarMach X σt σt' (Reads.ofState (seen X W ci σt y).m)
      (Reads.ofState (seen X W ci σt' (ar2, st2, cur2, certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true)).m) eC'
      (CutEnvV X eC pin (ma pi ar0 w0) Zn npin y psT) (alloc.vec.Vec.deref ro) stp ar st st2 Zn Zn') :
    BarTgt (ValOf X c σs (heapView X.arch X.prog σt) pi ci ar0 w0 (pw pi ar0 w0) y psT) X eC eC' pin W ci (cm pi ar0 w0)
      (ma pi ar0 w0) σt σt' X.segs.val[ci.val] y
      (ar2, st2, cur2, certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true) ar st cur step psT ps' := by
  obtain ⟨_, _, _, coh0, -, -, -, ⟨pf0, al0⟩, -⟩ := hb
  intro Zn vn npin vo coh hz
  rw [pwE] at vo
  obtain ⟨Zn', M⟩ := mach Zn npin hz
  rw [hRR] at retW
  have onlyP : OnlyPlaces (wArena ar) (fun p => ∃ r ∈ rets, p = .reg r) stp.writes.val := by
    intro w hw hne
    obtain ⟨r, hr, hloc⟩ := onlyR w hw hne
    exact ⟨.reg r.val, ⟨r, hr, rfl⟩, ⟨r, hloc, rfl⟩⟩
  obtain ⟨fz, mv, h, haspF⟩ := barPrem_walk_ty (ty := .Term) gcG hA ct hlt ht hpc hsg hi hte fa2 uq2 sia2 hstp hk hcol' noBsm pre chk s8 off sees memOpen
    (BeamcProofs.CertCheck.SlotRun.seen_mem X W ci σt'
      (ar2, st2, cur2, certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true))
    hRR hH onlyP (fun p hp => by obtain ⟨r, -, rfl⟩ := hp; rfl)
    (fun p hp => by obtain ⟨r, hr, rfl⟩ := hp; exact (retW r hr).imp (fun h => ⟨h, resTy⟩) (fun h => .inl h))
    (fun off hp => by obtain ⟨r, -, h⟩ := hp; cases h)
    (fun bar hbar r hr u hu => .inl (resTy bar hbar r hr u hu)) (.inl noF) coh0.1 pf0 al0 vo coh M
  exact ⟨Zn', fz, mv, .inl ⟨h, haspF, not_isNcBar_of_collects (σt := σt) (W := W) ht hpc hsg hi hte hstp hk hcol'⟩, M.zones⟩

end BeamcProofs.CertCheck.BarTgtWalk
