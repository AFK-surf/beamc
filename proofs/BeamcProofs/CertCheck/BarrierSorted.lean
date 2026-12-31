import BeamcProofs.CertCheck.FinishBarrierCollect
import BeamcProofs.CertCheck.BarResHeld

/-!
# FINISH-BARRIER-SORTED (P1, 12-19): the register table stays sorted across `barrier_gc_step`

`finish_barrier_spec`'s premise `sorted`: the register table after `barrier_gc_step` is sorted.
Non-collecting: the state is unchanged. Collecting (`gc_boundary`): loop 0's substitutions only
bind registers through `reg_get` (sorted insertion, `RegFile.reg_get_spec`), loop 1 keeps the
state, the register loop keeps every register's id (`RegOK`), the fact filter keeps the
registers. So the table is sorted whenever it was before: the walk's `CohAt` gives that
(`Below`).

* `subst_sorted`, `loop0_sorted`, `gcBoundary_sorted`, `barrierGc_sorted`;
* `cohAt_finishBarrier_c'` / `results_held'`: the collecting barrier's theorems with `sorted`
  discharged from the state before the barrier.
-/

namespace BeamcProofs.CertCheck.BarrierSorted

open Aeneas Aeneas.Std Result ControlFlow
open BeamcCore.CertCheck
open BeamcProofs.RouteB.Checker.MachInv
open BeamcProofs.SsaSym.W
open BeamcProofs.CertCheck.Coh
open BeamcProofs.CertCheck.Walk
open BeamcProofs.CertCheck.RegFile (Sorted)
open BeamcProofs.Ssa (bind_eq_ok)

local macro "okc " h:ident : tactic =>
  `(tactic| first
    | (have h' := Result.ok_injective $h:ident; cases h')
    | (simp at $h:ident))

/-- `rebuild` keeps the register table sorted. -/
theorem rebuild_sorted {ar ar' : Arena} {st st' : MState} {memo : Slice (U32 × U32)} {x r : U32}
    (h : certcheck_mach.rebuild ar st memo x = ok (r, ar', st')) (hs : Sorted st.regs.val) :
    Sorted st'.regs.val := by
  rcases BeamcProofs.CertCheck.SubstState.rebuild_state h with rfl | ⟨rg, hg⟩ | ⟨-, -, rfl⟩
  · exact hs
  · exact (BeamcProofs.CertCheck.RegFile.reg_get_spec hs hg).1
  · exact hs

/-- `subst` keeps the register table sorted. -/
theorem subst_sorted {ar ar' : Arena} {st st' : MState} {n r : U32}
    (h : certcheck_mach.subst ar st n = ok (r, ar', st')) (hs : Sorted st.regs.val) :
    Sorted st'.regs.val :=
  (BeamcProofs.CertCheck.SubstMemo.subst_sound (Good := fun _ _ _ _ => True)
    (Step := fun a b => Sorted a.2.regs.val → Sorted b.2.regs.val)
    (fun _ h0 => h0) (fun _ _ _ h1 h2 h0 => h2 (h1 h0)) (fun _ _ _ _ _ _ _ _ => trivial)
    (fun _ _ _ _ _ _ _ hr => ⟨fun h0 => rebuild_sorted hr h0, fun _ _ _ => trivial⟩) h).1 hs

/-- `gc_boundary`'s loop 0 keeps the register table sorted. -/
theorem loop0_sorted {ar ar' : Arena} {st st' : MState} {ep : U32} {ok1 ok' : Bool}
    {carry carry' uncarried uncarried' : alloc.vec.Vec (U32 × U8 × U32)}
    {rs : alloc.vec.Vec (U32 × U8)} {i : Usize}
    (h : certcheck_mach.gc_boundary_loop0 ar st ep ok1 carry uncarried rs i =
      ok (ar', st', ok', carry', uncarried'))
    (hs : Sorted st.regs.val) : Sorted st'.regs.val := by
  unfold certcheck_mach.gc_boundary_loop0 at h
  refine BeamcProofs.Opt.Escape.loop_success
    (fun (x : Arena × MState × Bool × alloc.vec.Vec (U32 × U8 × U32) ×
      alloc.vec.Vec (U32 × U8 × U32) × Usize) =>
      certcheck_mach.gc_boundary_loop0.body ep rs x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2)
    (fun x => Sorted x.2.1.regs.val)
    (fun (y : Arena × MState × Bool × alloc.vec.Vec (U32 × U8 × U32) ×
      alloc.vec.Vec (U32 × U8 × U32)) => Sorted y.2.1.regs.val)
    ?_ ?_ _ _ hs h
  · rintro ⟨a1, s1, o1, c1, u1, i1⟩ ⟨a2, s2, o2, c2, u2, i2⟩ I step
    dsimp only at I ⊢
    unfold certcheck_mach.gc_boundary_loop0.body at step
    (try dsimp only at step) <;> split at step
    · (try dsimp only at step) <;> split at step
      · obtain ⟨⟨addr, w⟩, -, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨⟨a, ar1, st1⟩, hsub, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨⟨ar2, st2, ok2, carry1, unc1⟩, hb, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨i3, -, step⟩ := (bind_eq_ok _ _ _).mp step
        have e := Result.ok_injective step
        simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
        obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := e
        have hs1 := subst_sorted hsub I
        have est : st2 = st1 := by
          split at hb
          · have e := Result.ok_injective hb
            simp only [Prod.mk.injEq] at e
            exact e.2.1.symm
          · obtain ⟨b, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
            obtain ⟨⟨a1', b1, v, vu⟩, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
            have e := Result.ok_injective hb
            simp only [Prod.mk.injEq] at e
            exact e.2.1.symm
        rw [est]; exact hs1
      · okc step
    · okc step
  · rintro ⟨a1, s1, o1, c1, u1, i1⟩ y I step
    dsimp only at I ⊢
    unfold certcheck_mach.gc_boundary_loop0.body at step
    (try dsimp only at step) <;> split at step
    · (try dsimp only at step) <;> split at step
      · obtain ⟨⟨addr, w⟩, -, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨⟨a, ar1, st1⟩, -, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨⟨ar2, st2, ok2, carry1, unc1⟩, -, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨i3, -, step⟩ := (bind_eq_ok _ _ _).mp step
        okc step
      · have e := Result.ok_injective step
        simp only [ControlFlow.done.injEq] at e
        subst e; exact I
    · have e := Result.ok_injective step
      simp only [ControlFlow.done.injEq] at e
      subst e; exact I

set_option maxHeartbeats 3000000 in
/-- **`gc_boundary` keeps the register table sorted.** -/
theorem gcBoundary_sorted (R : Reads) {ar ar2 : Arena} {st st2 : MState}
    {roots saved : Slice opt_verify.seg.Loc} {en : Bool} {o : Option (alloc.vec.Vec (U32 × U8 × U32))}
    (h : certcheck_mach.gc_boundary ar st roots saved en = ok (o, ar2, st2))
    (hs : Sorted st.regs.val) : Sorted st2.regs.val := by
  unfold certcheck_mach.gc_boundary at h
  obtain ⟨bm, -, h⟩ := (bind_eq_ok _ _ _).mp h
  split at h
  · have e := Result.ok_injective h
    simp only [Prod.mk.injEq] at e
    obtain ⟨-, -, rfl⟩ := e
    exact hs
  obtain ⟨known, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨rs, hrs, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨⟨ar1, st1, ok1, carry, uncarried⟩, h0, h⟩ :=
    (bind_eq_ok (α := Arena × MState × Bool × alloc.vec.Vec (U32 × U8 × U32) ×
      alloc.vec.Vec (U32 × U8 × U32)) _ _ _).mp h
  obtain ⟨⟨ar2', v, i, v1, i1, v2, i2, i3, v3, v4, rv, v5, v6, i4, i5, i6, v7, i7, mvd, pst, cs, crb, carry1⟩, h1, h⟩ :=
    (bind_eq_ok (α := Arena × alloc.vec.Vec (U32 × U32) × U32 × alloc.vec.Vec (U32 × U8 × U32) × U32 × alloc.vec.Vec (U32 × U32) × I64 × I64 × alloc.vec.Vec U32 × alloc.vec.Vec Bool × alloc.vec.Vec Bool × alloc.vec.Vec (U32 × U64) × alloc.vec.Vec (U32 × I64) × U32 × U32 × I64 × alloc.vec.Vec (U32 × U32) × Usize × alloc.vec.Vec (U32 × U32 × U32) × alloc.vec.Vec certcheck_mach.Past × alloc.vec.Vec U32 × alloc.vec.Vec (U32 × U32 × U64) × alloc.vec.Vec (U32 × U8 × U32)) _ _ _).mp h
  obtain ⟨carry2, -, h⟩ :=
    (bind_eq_ok (α := alloc.vec.Vec (U32 × U8 × U32)) _ _ _).mp h
  obtain ⟨cl, hcl, h⟩ := (bind_eq_ok (α := certcheck_mach.Past) _ _ _).mp h
  obtain ⟨old, hold, h⟩ := (bind_eq_ok (α := alloc.vec.Vec (U32 × U32)) _ _ _).mp h
  obtain ⟨⟨ar3, v8⟩, h2, h⟩ := (bind_eq_ok (α := Arena × alloc.vec.Vec (U32 × U32)) _ _ _).mp h
  obtain ⟨stM, hf, h⟩ := (bind_eq_ok (α := MState) _ _ _).mp h
  obtain ⟨stF, hrm, h⟩ := (bind_eq_ok (α := MState) _ _ _).mp h
  obtain ⟨stK, hckm, h⟩ := (bind_eq_ok (α := MState) _ _ _).mp h
  have hs1 := loop0_sorted h0 hs
  obtain ⟨-, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, -⟩ :=
    BeamcProofs.CertCheck.ApplyGcMem.loop1_spec R h1
  obtain ⟨-, hlen, hreg⟩ := BeamcProofs.CertCheck.ApplyGc.loop2_spec h2
  have hv8 : Sorted v8.val := by
    show List.Pairwise (fun a b => a.1.val < b.1.val) v8.val
    rw [List.pairwise_iff_getElem]
    intro a b ha hb hab
    have k1 := (hreg a (hlen ▸ ha) ha).1
    have k2 := (hreg b (hlen ▸ hb) hb).1
    rw [k1, k2]
    exact BeamcProofs.CertCheck.RegFile.sorted_lt hs1 _ _ hab
  unfold certcheck_mach.gc_filter_facts at hf
  obtain ⟨G, -, hf⟩ := (bind_eq_ok _ _ _).mp hf
  obtain ⟨T, -, hf⟩ := (bind_eq_ok _ _ _).mp hf
  obtain ⟨Z, -, hf⟩ := (bind_eq_ok _ _ _).mp hf
  obtain ⟨C, -, hf⟩ := (bind_eq_ok _ _ _).mp hf
  okc hf
  obtain ⟨Mv, Pa, rfl⟩ := BeamcProofs.CertCheck.ApplyGcMem.record_moved_eq hrm
  obtain ⟨T', G', Z', rfl, -, -, -⟩ := BeamcProofs.CertCheck.ApplyGcSpec.carry_known_moved_spec hckm
  split at h
  · obtain ⟨⟨ar4, st4, c4⟩, hcm, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨-, ⟨Mv2, -, -, rfl, -, -, -, -⟩, -⟩ :=
      BeamcProofs.CertCheck.ApplyGcMem.carry_moved_root_slots_spec hcm
    have e := Result.ok_injective h
    simp only [Prod.mk.injEq] at e
    obtain ⟨-, -, rfl⟩ := e
    exact hv8
  · have e := Result.ok_injective h
    simp only [Prod.mk.injEq] at e
    obtain ⟨-, -, rfl⟩ := e
    exact hv8

/-- **FINISH-BARRIER-SORTED**: `barrier_gc_step` keeps the register table sorted. -/
theorem barrierGc_sorted (R : Reads) {ar ar1 : Arena} {st st1 : MState}
    {kind : opt_verify.seg.StepKind} {ws : Slice SegWrite} {o : Option (alloc.vec.Vec (U32 × U8 × U32))}
    (h : certcheck_mach.barrier_gc_step ar st kind ws = ok (o, ar1, st1))
    (hs : Sorted st.regs.val) : Sorted st1.regs.val := by
  unfold certcheck_mach.barrier_gc_step at h
  cases kind with
  | Barrier op imm args roots =>
    try dsimp only at h
    obtain ⟨b, -, h⟩ := (bind_eq_ok _ _ _).mp h
    split at h
    · obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
      split at h
      swap
      · have e := Result.ok_injective h
        simp only [Prod.mk.injEq] at e
        obtain ⟨-, -, rfl⟩ := e
        exact hs
      obtain ⟨sv, -, h⟩ := (bind_eq_ok _ _ _).mp h
      exact gcBoundary_sorted R h hs
    · obtain ⟨b1, -, h⟩ := (bind_eq_ok _ _ _).mp h
      split at h
      · obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
        have e := Result.ok_injective h
        simp only [Prod.mk.injEq] at e
        obtain ⟨-, -, rfl⟩ := e
        exact hs
      · have e := Result.ok_injective h
        simp only [Prod.mk.injEq] at e
        obtain ⟨-, -, rfl⟩ := e
        exact hs
  | _ =>
    try dsimp only at h
    have e := Result.ok_injective h
    simp only [Prod.mk.injEq] at e
    obtain ⟨-, -, rfl⟩ := e
    exact hs

variable {Zn : BeamcProofs.CertCheck.Region.Zones}
variable {hv : BeamcProofs.Sim.HeapView}
variable {cm : Nat → Nat → Option BeamcProofs.Sim.Memory}
variable {ma : BeamcProofs.SsaSym.W.Openings}
variable {vn : Nat → Option (BeamcCore.Opt.ssa.ValType × BeamcProofs.Spec.FullVal)}
variable {pin : Nat → Option (BitVec 64)}
variable {lits : certcheck_word.Lits}

/-- **The collecting barrier's walk step with FINISH-BARRIER-SORTED discharged**, for `CohAtP P`
(`CohAtW`: `P := WalkEnv …`): the register
table before the barrier is sorted (`CohAt`'s `Below`), so it is after `barrier_gc_step`. -/
theorem cohAtP_finishBarrier_c' {P P' : BeamcProofs.SsaSym.W.WEnv → Prop}
    (hP : BeamcProofs.CertCheck.Walk.FrameStable P) (hP' : BeamcProofs.CertCheck.Walk.FrameStable P') (R R' : Reads) {s : opt_verify.seg.Segment} {ar ar' : Arena}
    {st st' : MState} {step : U32} {results terms : Slice U32} {cur cur' : certcheck_mach.Cursor}
    (h : certcheck_mach.finish_barrier ar s st step results terms cur = ok (true, ar', st', cur'))
    (c : BeamcProofs.CertCheck.Walk.CohAtP P Zn R hv cm ma vn pin lits (ar, st)) (fa : Facts ar')
    (nnv : BeamcProofs.CertCheck.Extend.NoNewVal (wArena ar) (wArena ar')) (sia : InArena (ar', st'))
    (col : ∀ stp, s.steps.val[step.val]? = some stp → ∀ op imm args roots,
      stp.kind = .Barrier op imm args roots → certcheck_mach.barrier_collects op = ok true)
    (resNodes : ∀ y ∈ results.val, (∃ k, ar.nodes.val[y.val]? = some (.Fresh k)) ∨
      ∃ k, ar.nodes.val[y.val]? = some (.Val k))
    (termsRes : ∀ t ∈ terms.val, (∃ k, ar.nodes.val[t.val]? = some (.Fresh k)) ∨
      ∃ k, ar.nodes.val[t.val]? = some (.Val k))
    {Zn' : BeamcProofs.CertCheck.Region.Zones} {hv' : BeamcProofs.Sim.HeapView}
    (prem : BeamcProofs.CertCheck.FinishBarrierCollect.BarGcPrem Zn Zn' R R' hv hv' ma pin vn lits s
      step ar st results terms ar' st' P P')
    (hMv : ∀ m ∈ st.moved.val, m.1.val ≤ st.epoch.val) :
    BeamcProofs.CertCheck.Walk.CohAtP P' Zn' R' hv' cm ma vn (fun _ => none) lits (ar', st') :=
  BeamcProofs.CertCheck.FinishBarrierCollect.cohAtP_finishBarrier_c hP hP' R R' h c fa nnv sia col
    (fun _ _ _ _ _ _ hg => barrierGc_sorted R hg c.1.1) resNodes termsRes prem hMv

/-- **`cohAtP_finishBarrier_c'` keeping the pins of the pending results `Pend`** (BAR-RES-REPR):
the collecting barrier's walk step with FINISH-BARRIER-SORTED discharged, for `CohAtP P`
(`CohAtW`: `P := WalkEnv …`): the register
table before the barrier is sorted (`CohAt`'s `Below`), so it is after `barrier_gc_step`. -/
theorem cohAtP_finishBarrier_c'_keepPend {P P' : BeamcProofs.SsaSym.W.WEnv → Prop}
    (hP : BeamcProofs.CertCheck.Walk.FrameStable P) (hP' : BeamcProofs.CertCheck.Walk.FrameStable P') (R R' : Reads) {s : opt_verify.seg.Segment} {ar ar' : Arena}
    {st st' : MState} {step : U32} {results terms : Slice U32} {cur cur' : certcheck_mach.Cursor}
    (h : certcheck_mach.finish_barrier ar s st step results terms cur = ok (true, ar', st', cur'))
    (c : BeamcProofs.CertCheck.Walk.CohAtP P Zn R hv cm ma vn pin lits (ar, st)) (fa : Facts ar')
    (nnv : BeamcProofs.CertCheck.Extend.NoNewVal (wArena ar) (wArena ar')) (sia : InArena (ar', st'))
    (col : ∀ stp, s.steps.val[step.val]? = some stp → ∀ op imm args roots,
      stp.kind = .Barrier op imm args roots → certcheck_mach.barrier_collects op = ok true)
    (resNodes : ∀ y ∈ results.val, (∃ k, ar.nodes.val[y.val]? = some (.Fresh k)) ∨
      ∃ k, ar.nodes.val[y.val]? = some (.Val k))
    (termsRes : ∀ t ∈ terms.val, (∃ k, ar.nodes.val[t.val]? = some (.Fresh k)) ∨
      ∃ k, ar.nodes.val[t.val]? = some (.Val k))
    {Zn' : BeamcProofs.CertCheck.Region.Zones} {hv' : BeamcProofs.Sim.HeapView}
    (Pend : Nat → Prop) [DecidablePred Pend]
    {mv : Nat → Option (BitVec 64)}
    (prem : BeamcProofs.CertCheck.FinishBarrierCollect.BarGcPrem Zn Zn' R R' hv hv' ma pin vn lits s
      step ar st results terms ar' st' P P' mv)
    (pok : BeamcProofs.CertCheck.FinishBarrierCollect.BarPendOK Pend R lits s step ar st results terms ar'
      st') (ps : BeamcProofs.CertCheck.WalkGcStep.PendStable P' Pend)
    (hMv : ∀ m ∈ st.moved.val, m.1.val ≤ st.epoch.val) :
    BeamcProofs.CertCheck.Walk.CohAtP P' Zn' R' hv' cm ma vn (fun x => if Pend x then pin x else mv x) lits
      (ar', st') :=
  BeamcProofs.CertCheck.FinishBarrierCollect.cohAtP_finishBarrier_c_keepPend hP hP' R R' h c fa nnv sia col
    (fun _ _ _ _ _ _ hg => barrierGc_sorted R hg c.1.1) resNodes termsRes Pend prem pok ps hMv

/-- **The collecting barrier's walk step with FINISH-BARRIER-SORTED discharged**: the register
table before the barrier is sorted (`CohAt`'s `Below`), so it is after `barrier_gc_step`. -/
theorem cohAt_finishBarrier_c' (R R' : Reads) {s : opt_verify.seg.Segment} {ar ar' : Arena}
    {st st' : MState} {step : U32} {results terms : Slice U32} {cur cur' : certcheck_mach.Cursor}
    (h : certcheck_mach.finish_barrier ar s st step results terms cur = ok (true, ar', st', cur'))
    (c : CohAt Zn R hv cm ma vn pin lits (ar, st)) (fa : Facts ar')
    (nnv : BeamcProofs.CertCheck.Extend.NoNewVal (wArena ar) (wArena ar')) (sia : InArena (ar', st'))
    (col : ∀ stp, s.steps.val[step.val]? = some stp → ∀ op imm args roots,
      stp.kind = .Barrier op imm args roots → certcheck_mach.barrier_collects op = ok true)
    (resNodes : ∀ y ∈ results.val, (∃ k, ar.nodes.val[y.val]? = some (.Fresh k)) ∨
      ∃ k, ar.nodes.val[y.val]? = some (.Val k))
    (termsRes : ∀ t ∈ terms.val, (∃ k, ar.nodes.val[t.val]? = some (.Fresh k)) ∨
      ∃ k, ar.nodes.val[t.val]? = some (.Val k))
    {Zn' : BeamcProofs.CertCheck.Region.Zones} {hv' : BeamcProofs.Sim.HeapView}
    (prem : BeamcProofs.CertCheck.FinishBarrierCollect.BarGcPrem Zn Zn' R R' hv hv' ma pin vn lits s
      step ar st results terms ar' st' (fun _ => True) (fun _ => True))
    (hMv : ∀ m ∈ st.moved.val, m.1.val ≤ st.epoch.val) :
    CohAt Zn' R' hv' cm ma vn (fun _ => none) lits (ar', st') :=
  BeamcProofs.CertCheck.FinishBarrierCollect.cohAt_finishBarrier_c R R' h c fa nnv sia col
    (fun _ _ _ _ _ _ hg => barrierGc_sorted R hg c.1.1) resNodes termsRes prem hMv

/-- **BAR-RES-HELD with FINISH-BARRIER-SORTED discharged** (the register table before the barrier
sorted). -/
theorem results_held' (R : Reads) {s : opt_verify.seg.Segment} {ar ar' : Arena} {st st' : MState}
    {step : U32} {results terms : Slice U32} {cur cur' : certcheck_mach.Cursor}
    (h : certcheck_mach.finish_barrier ar s st step results terms cur = ok (true, ar', st', cur'))
    (hs : Sorted st.regs.val)
    (nonNone : ∀ t ∈ results.val, t ≠ ssa_sym.sym.NONE)
    (noMem : ∀ stp, s.steps.val[step.val]? = some stp → FinishBarrierRun.NoMemVal stp.writes.val) :
    ∀ t ∈ results.val, ∃ e ∈ st'.regs.val, e.2 = t :=
  BeamcProofs.CertCheck.BarResHeld.results_held h
    (fun _ _ _ _ _ _ hg => barrierGc_sorted R hg hs) nonNone noMem

/-! ### BAR-RES-NONNONE (P1, 12-21): every result is a node, not `NONE`

`results_held`'s premise `nonNone`. A result is a node of the arena before the barrier
(`resNodes`: `Fresh` or a paired `Val`), so its id is below the arena's length, and the walk's
`Coh` keeps the arena at most `2^32 - 1` nodes (`Coh.small`, from `ArenaOk.intern_small32`), so
the id is not `NONE = 2^32 - 1`. -/

/-- **BAR-RES-NONNONE**: a node id of an arena of at most `2^32 - 1` nodes is not `NONE`. -/
theorem nonNone_of_nodes {ar : Arena} {results : Slice U32}
    (small : ar.nodes.val.length ≤ 4294967295)
    (resNodes : ∀ y ∈ results.val, (∃ k, ar.nodes.val[y.val]? = some (.Fresh k)) ∨
      ∃ k, ar.nodes.val[y.val]? = some (.Val k)) :
    ∀ t ∈ results.val, t ≠ ssa_sym.sym.NONE := by
  intro t ht he
  have hlt : t.val < ar.nodes.val.length := by
    rcases resNodes t ht with ⟨k, hk⟩ | ⟨k, hk⟩ <;> exact (List.getElem?_eq_some_iff.mp hk).1
  have hv : t.val = 4294967295 := by rw [he]; exact BeamcProofs.CertCheck.Coh.none_val
  omega

/-- The walk's `CohAtP` bounds the arena (`Coh.small`). -/
theorem cohAtP_small {P : BeamcProofs.SsaSym.W.WEnv → Prop} {R : Reads} {ar : Arena} {st : MState}
    (c : BeamcProofs.CertCheck.Walk.CohAtP P Zn R hv cm ma vn pin lits (ar, st)) :
    ar.nodes.val.length ≤ 4294967295 :=
  let ⟨_, _, _, _, _, _, _, hc, _⟩ := c
  hc.small

/-- **BAR-RES-HELD with FINISH-BARRIER-SORTED and BAR-RES-NONNONE discharged**: from the walk's
`CohAtP` before the barrier (sorted registers, a bounded arena) and the results being arena nodes
(`resNodes`), every result is held by a register after it. -/
theorem results_held'' {P : BeamcProofs.SsaSym.W.WEnv → Prop} (R : Reads) {s : opt_verify.seg.Segment}
    {ar ar' : Arena} {st st' : MState}
    {step : U32} {results terms : Slice U32} {cur cur' : certcheck_mach.Cursor}
    (h : certcheck_mach.finish_barrier ar s st step results terms cur = ok (true, ar', st', cur'))
    (c : BeamcProofs.CertCheck.Walk.CohAtP P Zn R hv cm ma vn pin lits (ar, st))
    (resNodes : ∀ y ∈ results.val, (∃ k, ar.nodes.val[y.val]? = some (.Fresh k)) ∨
      ∃ k, ar.nodes.val[y.val]? = some (.Val k))
    (noMem : ∀ stp, s.steps.val[step.val]? = some stp → FinishBarrierRun.NoMemVal stp.writes.val) :
    ∀ t ∈ results.val, ∃ e ∈ st'.regs.val, e.2 = t :=
  results_held' R h c.1.1 (nonNone_of_nodes (cohAtP_small c) resNodes) noMem

/-- Every result is held at some place after the barrier. -/
theorem results_has' (R : Reads) {s : opt_verify.seg.Segment} {ar ar' : Arena} {st st' : MState}
    {step : U32} {results terms : Slice U32} {cur cur' : certcheck_mach.Cursor}
    (h : certcheck_mach.finish_barrier ar s st step results terms cur = ok (true, ar', st', cur'))
    (hs : Sorted st.regs.val) (nonNone : ∀ t ∈ results.val, t ≠ ssa_sym.sym.NONE) :
    ∀ t ∈ results.val, ∃ p, BarPlace.Has (wArena ar) st' p t.val :=
  BeamcProofs.CertCheck.BarResHeld.results_has h (fun _ _ _ _ _ _ hg => barrierGc_sorted R hg hs) nonNone

/-- `BarResHeld.results_at` from the state before the barrier. -/
theorem results_at' (R : Reads) {s : opt_verify.seg.Segment} {ar ar' : Arena} {st st' : MState}
    {step : U32} {results terms : Slice U32} {cur cur' : certcheck_mach.Cursor}
    (h : certcheck_mach.finish_barrier ar s st step results terms cur = ok (true, ar', st', cur'))
    (hs : Sorted st.regs.val) {stp : opt_verify.seg.SymStep} (hstp : s.steps.val[step.val]? = some stp) :
    results.val.length = BarResHeld.valued stp.writes.val ∧
    ∀ j (hj : j < stp.writes.val.length) a wd, stp.writes.val[j].loc = .Mem a wd →
      FinishBarrierRun.CtxXNode ar a.val ∧ stp.writes.val[j].val ≠ ssa_sym.sym.NONE ∧
        ∃ hm : BarResHeld.valued (stp.writes.val.take j) < results.val.length,
          (a, wd, results.val[BarResHeld.valued (stp.writes.val.take j)]) ∈ st'.mem.val :=
  BeamcProofs.CertCheck.BarResHeld.results_at h (fun _ _ _ _ _ _ hg => barrierGc_sorted R hg hs) hstp

/-- `results_has'` from the walk's `CohAtP` before the barrier (as `results_held''`). -/
theorem results_has'' {P : BeamcProofs.SsaSym.W.WEnv → Prop} (R : Reads) {s : opt_verify.seg.Segment}
    {ar ar' : Arena} {st st' : MState}
    {step : U32} {results terms : Slice U32} {cur cur' : certcheck_mach.Cursor}
    (h : certcheck_mach.finish_barrier ar s st step results terms cur = ok (true, ar', st', cur'))
    (c : BeamcProofs.CertCheck.Walk.CohAtP P Zn R hv cm ma vn pin lits (ar, st))
    (resNodes : ∀ y ∈ results.val, (∃ k, ar.nodes.val[y.val]? = some (.Fresh k)) ∨
      ∃ k, ar.nodes.val[y.val]? = some (.Val k)) :
    ∀ t ∈ results.val, ∃ p, BarPlace.Has (wArena ar) st' p t.val :=
  results_has' R h c.1.1 (nonNone_of_nodes (cohAtP_small c) resNodes)

/-- **`GcMachBarrier.gcMach_of_barrier`'s `termsHeld`**, discharged: the term facts are results
(`tsub`, `TgtBarrier.termSubset_sub`) and every result is held (`results_has''`). -/
theorem termsHeld_of {P : BeamcProofs.SsaSym.W.WEnv → Prop} (R : Reads) {s : opt_verify.seg.Segment}
    {ar ar' arB : Arena} {st st' : MState}
    {step : U32} {results terms : Slice U32} {cur cur' : certcheck_mach.Cursor}
    (h : certcheck_mach.finish_barrier ar s st step results terms cur = ok (true, ar', st', cur'))
    (c : BeamcProofs.CertCheck.Walk.CohAtP P Zn R hv cm ma vn pin lits (ar, st))
    (resNodes : ∀ y ∈ results.val, (∃ k, ar.nodes.val[y.val]? = some (.Fresh k)) ∨
      ∃ k, ar.nodes.val[y.val]? = some (.Val k))
    (tsub : ∀ t ∈ terms.val, t ∈ results.val) (pre : ar.nodes.val <+: arB.nodes.val) :
    ∀ t ∈ terms.val, ∀ k, ar.nodes.val[t.val]? = some (.Val k) →
      t ∈ results.val ∧ ∃ p, BarPlace.Has (wArena arB) st' p t.val :=
  fun t ht _ _ => ⟨tsub t ht, (results_has'' R h c resNodes t (tsub t ht)).imp fun _ hp =>
    hp.mono (BeamcProofs.CertCheck.Coh.wArena_prefix pre)⟩

end BeamcProofs.CertCheck.BarrierSorted
