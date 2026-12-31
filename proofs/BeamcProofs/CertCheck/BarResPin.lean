import BeamcProofs.CertCheck.EventBarrier
import BeamcProofs.CertCheck.BarResNew
import BeamcProofs.CertCheck.BifCmpWalk

/-! # BAR-RES-REPR, the pins of a barrier's results (LV)

`GcMachBarrier.gcMach_of_barrier` asks that a result a place (a register, a `ctx` word: `BarPlace`) holds after the
barrier is pinned to that place's word after the call: `resFresh` (a new `Fresh` result) and `resPin` (a paired `Val`
of a non-`Term` lane). Both are proved here from the event's parts, at the composer's pins
`(npin x).or (fz x)`:

* **a new result** (`tgt_event_loop1` made it, at or above the event's arena length `n0`) has no pin
  in `npin` (`Walk.Pinned` pins only nodes of the arena) and gets the composer's word `fzOf`: the
  word after the call of a place holding it. Only one place holds it (`placeOne_c`): a carried memory word is
  no `Fresh`, no register held it before the event, the collection only keeps register nodes or makes new ones above the
  grown arena (`gcBoundary_regsFrom`), so it was written by the barrier's write loop, which binds the
  distinct results in order (`FinishRun`'s `Mono`);
* **a paired result** is pending at the event (`resPend`: its `bar_res` entry's step is the one being
  passed, BAR-STEP-ONCE), so `PendPinned` gives its pin, the prophecy word, which is the register's
  by the named premise `pwRet` (`EventBarrier.resPin_pend`).
-/

namespace BeamcProofs.CertCheck.BarResPin

open Aeneas Aeneas.Std Result ControlFlow
open BeamcCore.CertCheck
open BeamcProofs.RouteB.Checker.MachInv
open BeamcProofs.SsaSym.W
open BeamcProofs.CertCheck.Coh
open BeamcProofs.CertCheck.PendPin
open BeamcProofs.CertCheck.SubstState (Below SStep sstep_same sstep_refl sstep_trans substS)
open BeamcProofs.CertCheck.FinishBarrierRun (FinishRun)
open BeamcProofs.CertCheck.FinishBarrier (WritesReg)
open BeamcProofs.Ssa (bind_eq_ok)
open BeamcProofs.CertCheck.ApplyGcSpec (BoundaryOut)
open BeamcProofs.CertCheck.BarPlace

local macro "okc " h:ident : tactic =>
  `(tactic| first
    | (have h' := Result.ok_injective $h:ident; cases h')
    | (simp at $h:ident))

/-! ## The registers a collection leaves -/

set_option maxHeartbeats 3000000 in
/-- **Loop 0 of `gc_boundary` moves along `SStep`** (a substitution per root slot, then reads): the
registers it adds hold new `Fresh` nodes. -/
theorem gcLoop0_sstep (R : Reads) {ep : U32} {rs : alloc.vec.Vec (U32 × U8)}
    {ar ar1 : Arena} {st st1 : MState} {ok0 ok1 : Bool}
    {c0 u0 carry uncarried : alloc.vec.Vec (U32 × U8 × U32)} {i0 : Usize}
    (h : certcheck_mach.gc_boundary_loop0 ar st ep ok0 c0 u0 rs i0 =
      ok (ar1, st1, ok1, carry, uncarried)) :
    SStep (ar, st) (ar1, st1) := by
  unfold certcheck_mach.gc_boundary_loop0 at h
  refine BeamcProofs.Opt.Escape.loop_success _
    (fun x : Arena × MState × Bool × alloc.vec.Vec (U32 × U8 × U32) ×
      alloc.vec.Vec (U32 × U8 × U32) × Usize => SStep (ar, st) (x.1, x.2.1))
    (fun y : Arena × MState × Bool × alloc.vec.Vec (U32 × U8 × U32) ×
      alloc.vec.Vec (U32 × U8 × U32) => SStep (ar, st) (y.1, y.2.1))
    ?cont ?done _ _ (sstep_refl _) h
  case done =>
    rintro ⟨ar', st', o, c, u, i⟩ y ch step
    unfold certcheck_mach.gc_boundary_loop0.body at step
    try dsimp only at step ch
    split at step
    · split at step
      · obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
        okc step
      · okc step; exact ch
    · okc step; exact ch
  case cont =>
    rintro ⟨ar', st', o, c, u, i⟩ ⟨ar'', st'', o', c', u', i'⟩ ch step
    unfold certcheck_mach.gc_boundary_loop0.body at step
    try dsimp only at step ch
    split at step
    · split at step
      · obtain ⟨⟨addr, w⟩, -, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨⟨a, ar1, st1⟩, hs, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨⟨ar2, st2, ok2, carry1, unc1⟩, hb, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨i2, -, step⟩ := (bind_eq_ok _ _ _).mp step
        have e := Result.ok_injective step
        simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
        obtain ⟨rfl, rfl, -⟩ := e
        have k1 := sstep_trans _ _ _ ch (substS R hs).1
        split at hb
        · okc hb; exact k1
        · obtain ⟨b, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
          obtain ⟨⟨a1, b1, v, vu⟩, hab, hb⟩ := (bind_eq_ok _ _ _).mp hb
          okc hb
          refine sstep_trans _ _ _ k1
            (sstep_same (BeamcProofs.CertCheck.Rebuild.step_of_grows ?_) rfl)
          split at hab
          · try obtain ⟨_, -, hab⟩ := (bind_eq_ok _ _ _).mp hab
            split at hab
            · obtain ⟨⟨v1, ar3⟩, hr, hab⟩ := (bind_eq_ok _ _ _).mp hab
              obtain ⟨⟨b2, v2, vu2⟩, -, hab⟩ := (bind_eq_ok _ _ _).mp hab
              okc hab
              have g := BeamcProofs.CertCheck.ApplyGcMem.mem_read_grows hr
              exact ⟨g.1, g.2⟩
            · okc hab; exact ⟨List.prefix_refl _, id⟩
          · okc hab; exact ⟨List.prefix_refl _, id⟩
      · okc step
    · okc step

/-- No overflow after a growth, none before. -/
private theorem no_back {a b : Arena} (g : a.overflow = true → b.overflow = true)
    (no : b.overflow = false) : a.overflow = false := by
  cases h : a.overflow
  · rfl
  · rw [g h] at no; cases no

set_option maxHeartbeats 3000000 in
/-- **A register after `gc_boundary` holds a node it held before, or a new one.** -/
theorem gcBoundary_regsFrom (R : Reads) {ar ar2 : Arena} {st st2 : MState}
    {roots saved : Slice opt_verify.seg.Loc} {en : Bool} {o : Option (alloc.vec.Vec (U32 × U8 × U32))}
    (h : certcheck_mach.gc_boundary ar st roots saved en = ok (o, ar2, st2))
    (ba : Below (ar, st)) (no : ar2.overflow = false) :
    ∀ r y, RegHolds st2 r y → RegHolds st r y ∨ ar.nodes.val.length ≤ y := by
  unfold certcheck_mach.gc_boundary at h
  obtain ⟨bm, -, h⟩ := (bind_eq_ok _ _ _).mp h
  split at h
  · have e := Result.ok_injective h
    simp only [Prod.mk.injEq] at e
    obtain ⟨-, rfl, rfl⟩ := e
    exact fun _ _ hr => .inl hr
  obtain ⟨en, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨rs, -, h⟩ := (bind_eq_ok _ _ _).mp h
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
  obtain ⟨Tk, Gk, Zk, rfl, -, -, -⟩ := BeamcProofs.CertCheck.ApplyGcSpec.carry_known_moved_spec hckm
  have s0 := gcLoop0_sstep R h0
  obtain ⟨g1, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, -⟩ :=
    BeamcProofs.CertCheck.ApplyGcMem.loop1_spec R h1
  obtain ⟨fg, hlen, hreg⟩ := BeamcProofs.CertCheck.ApplyGc.loop2_spec h2
  unfold certcheck_mach.gc_filter_facts at hf
  obtain ⟨G, -, hf⟩ := (bind_eq_ok _ _ _).mp hf
  obtain ⟨T, -, hf⟩ := (bind_eq_ok _ _ _).mp hf
  obtain ⟨Z, -, hf⟩ := (bind_eq_ok _ _ _).mp hf
  obtain ⟨C, -, hf⟩ := (bind_eq_ok _ _ _).mp hf
  okc hf
  obtain ⟨Mv, Pa, rfl⟩ := BeamcProofs.CertCheck.ApplyGcMem.record_moved_eq hrm
  have e2 : (ar3.nodes.val <+: ar2.nodes.val ∧ (ar3.overflow = true → ar2.overflow = true)) ∧
      ∃ Mv2, st2 = { st1 with regs := v8, terms := Tk, tags := Gk, sizes := Zk, ctx_slots := C, moved := Mv2, past := Pa, ctx_rem_bounds := alloc.vec.Vec.new _ } := by
    split at h
    · obtain ⟨⟨ar4, st4, c4⟩, hcm, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨fg4, ⟨Mv2, -, -, rfl, -, -, -, -⟩, -⟩ :=
        BeamcProofs.CertCheck.ApplyGcMem.carry_moved_root_slots_spec hcm
      have e := Result.ok_injective h
      simp only [Prod.mk.injEq] at e
      obtain ⟨-, rfl, rfl⟩ := e
      exact ⟨⟨fg4.1, fg4.2.1⟩, Mv2, rfl⟩
    · have e := Result.ok_injective h
      simp only [Prod.mk.injEq] at e
      obtain ⟨-, rfl, rfl⟩ := e
      exact ⟨⟨List.prefix_refl _, id⟩, Mv, rfl⟩
  obtain ⟨g34, Mv2, rfl⟩ := e2
  have no3 : ar3.overflow = false := no_back g34.2 no
  have no2 : ar2'.overflow = false := no_back fg.2.1 no3
  have no1 : ar1.overflow = false := no_back g1.2 no2
  have af := (s0.2 ba no1).2
  have l01 : ar.nodes.val.length ≤ ar1.nodes.val.length := s0.1.1.1.length_le
  have l12 : ar1.nodes.val.length ≤ ar2'.nodes.val.length := g1.1.length_le
  intro r y hr
  obtain ⟨e, he, h1', h2'⟩ := hr
  change e ∈ v8.val at he
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem he
  have hj1 : j < st1.regs.val.length := by rw [← hlen]; exact hj
  obtain ⟨hk, ⟨hn, -⟩ | hnew⟩ := hreg j hj1 hj
  · rcases af.1 r y ⟨st1.regs.val[j], List.getElem_mem hj1, by rw [← hk]; exact h1',
      by rw [← hn]; exact h2'⟩ with hold | hfr
    · exact .inl hold
    · exact .inr hfr.1
  · right
    have := (hnew no3).1
    omega

/-- **A register after `barrier_gc_step` holds a node it held before, or a new one.** -/
theorem barrierGc_regsFrom (R : Reads) {ar ar1 : Arena} {st st1 : MState}
    {kind : opt_verify.seg.StepKind} {ws : Slice SegWrite}
    {o : Option (alloc.vec.Vec (U32 × U8 × U32))}
    (h : certcheck_mach.barrier_gc_step ar st kind ws = ok (o, ar1, st1))
    (ba : Below (ar, st)) (no : ar1.overflow = false) :
    ∀ r y, RegHolds st1 r y → RegHolds st r y ∨ ar.nodes.val.length ≤ y := by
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
        exact fun _ _ hr => .inl hr
      obtain ⟨sv, -, h⟩ := (bind_eq_ok _ _ _).mp h
      exact gcBoundary_regsFrom R h ba no
    · obtain ⟨b1, -, h⟩ := (bind_eq_ok _ _ _).mp h
      split at h
      · obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
        have e := Result.ok_injective h
        simp only [Prod.mk.injEq] at e
        obtain ⟨-, -, rfl⟩ := e
        exact fun _ _ hr => .inl hr
      · have e := Result.ok_injective h
        simp only [Prod.mk.injEq] at e
        obtain ⟨-, -, rfl⟩ := e
        exact fun _ _ hr => .inl hr
  | _ =>
    try dsimp only at h
    have e := Result.ok_injective h
    simp only [Prod.mk.injEq] at e
    obtain ⟨-, -, rfl⟩ := e
    exact fun _ _ hr => .inl hr

/-! ## Collecting or not -/

/-- **A non-collecting barrier's `barrier_gc_step`** moves nothing, and carries only writes of the epoch
(`noncollect_frame_carry`). -/
theorem barrierGc_nc {ar ar1 : Arena} {st st1 : MState} {kind : opt_verify.seg.StepKind}
    {ws : Slice SegWrite} {c : alloc.vec.Vec (U32 × U8 × U32)}
    (h : certcheck_mach.barrier_gc_step ar st kind ws = ok (some c, ar1, st1))
    (nc : ∀ op imm args roots, kind = .Barrier op imm args roots →
      certcheck_mach.barrier_collects op = ok false) :
    (∀ e ∈ c.val, e ∈ st.mem.val) ∧ ar1 = ar ∧ st1 = st := by
  unfold certcheck_mach.barrier_gc_step at h
  cases kind with
  | Barrier op imm args roots =>
    obtain ⟨b, hb, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    rw [nc op imm args roots rfl] at hb
    cases Result.ok_injective hb
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨b1, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    split at h
    · obtain ⟨c1, hc1, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      have e := Result.ok_injective h
      simp only [Option.some.injEq, Prod.mk.injEq] at e
      obtain ⟨rfl, rfl, rfl⟩ := e
      refine ⟨fun e he => ?_, rfl, rfl⟩
      obtain ⟨k, hk, rfl, -⟩ := BeamcProofs.CertCheck.BifCmpWalk.frameCarry_spec hc1 e he
      exact List.getElem_mem hk
    · have e := Result.ok_injective h
      simp at e
  | _ =>
    have e := Result.ok_injective h
    simp at e

/-- **`barrier_gc_step`, accepted**: a collecting boundary, or nothing changes and only writes of the epoch are
carried. -/
theorem barrierGc_cases (R : Reads) {ar ar1 : Arena} {st st1 : MState} {kind : opt_verify.seg.StepKind}
    {ws : Slice SegWrite} {c : alloc.vec.Vec (U32 × U8 × U32)}
    (h : certcheck_mach.barrier_gc_step ar st kind ws = ok (some c, ar1, st1)) :
    (∃ roots saved arB stB, BoundaryOut R (certcheck_word.Lits.mk (alloc.vec.Vec.new _)) ar st roots saved true c true
      arB stB ar1 st1) ∨ ((∀ e ∈ c.val, e ∈ st.mem.val) ∧ ar1 = ar ∧ st1 = st) := by
  have col : (∀ op imm args roots, kind = .Barrier op imm args roots →
        certcheck_mach.barrier_collects op = ok true) ∨
      ∀ op imm args roots, kind = .Barrier op imm args roots →
        certcheck_mach.barrier_collects op = ok false := by
    have h' := h
    unfold certcheck_mach.barrier_gc_step at h'
    cases kind with
    | Barrier op imm args roots =>
      obtain ⟨b, hb, -⟩ := (bind_eq_ok _ _ _).mp h'
      cases b
      · exact .inr fun _ _ _ _ e => by cases e; exact hb
      · exact .inl fun _ _ _ _ e => by cases e; exact hb
    | _ => exact .inl fun _ _ _ _ e => by cases e
  rcases col with hc | hc
  · obtain ⟨op, imm, args, roots, sv, -, -, hgb⟩ := BeamcProofs.CertCheck.FinishBarrierCollect.barrierGc_c h hc
    obtain ⟨arB, stB, out⟩ := BeamcProofs.CertCheck.FinishBarrierCollect.gcBoundary_some R hgb
    exact .inl ⟨_, _, arB, stB, out⟩
  · exact .inr (barrierGc_nc h hc)

/-! ## One place per new result -/

/-- **A register holding a new result after the barrier was written with it**: `y` is a node of the
grown arena `ar1` at or above `n0`, and before the barrier registers hold only nodes below `n0`. -/
theorem written_new (R : Reads) {s : opt_verify.seg.Segment} {ar1 ar' : Arena} {st st' : MState}
    {step : U32} {results terms : Slice U32} {stp : opt_verify.seg.SymStep}
    {ws : alloc.vec.Vec SegWrite} {c : alloc.vec.Vec (U32 × U8 × U32)} {arA : Arena}
    {stA st2 st3 : MState} {v : alloc.vec.Vec U32}
    (run : FinishRun s ar1 st step results terms ar' st' stp ws c arA stA st2 v st3)
    (no' : ar'.overflow = false) (ba : Below (ar1, st)) {n0 : Nat}
    (belowA : ∀ r y, RegHolds st r y → y < n0) {r : Nat} {y : U32}
    (hy : n0 ≤ y.val) (hy1 : y.val < ar1.nodes.val.length) (hr : RegHolds st' r y.val) :
    ∃ j, ∃ (hj : j < ws.val.length), WritesReg ws.val j r ∧ ws.val[j].val = y := by
  obtain ⟨-, hg, hst2, -, wi, ⟨v1, -, est'⟩, -, -, -, -, -⟩ := run
  obtain ⟨fgA, -, -, -, hregs⟩ := wi
  have noA : arA.overflow = false := no_back fgA.2.1 no'
  have h1A : ar1.nodes.val.length ≤ arA.nodes.val.length :=
    (BeamcProofs.CertCheck.ApplyGcSpec.barrierGc_grow R hg).1.length_le
  have hr3 : RegHolds st3 r y.val := by
    obtain ⟨e, he, h1, h2⟩ := hr
    exact ⟨e, by rw [est'] at he; exact he, h1, h2⟩
  rcases hregs r y.val hr3 with ⟨hold, -⟩ | ⟨j, -, hjl, hw, ⟨-, hyv⟩ | ⟨-, hyv⟩⟩
  · exfalso
    obtain ⟨Tnk, -, -, hne2⟩ := hst2
    obtain ⟨ie, ve, -, -, est2⟩ := BeamcProofs.CertCheck.FinishBarrier.new_epoch_eq hne2
    have holdA : RegHolds stA r y.val := by
      obtain ⟨e, he, h1, h2⟩ := hold
      exact ⟨e, by rw [est2] at he; exact he, h1, h2⟩
    rcases barrierGc_regsFrom R hg ba noA r y.val holdA with h0 | h0
    · have := belowA r y.val h0
      omega
    · omega
  · exact ⟨j, hjl, hw, UScalar.eq_of_val_eq hyv.symm⟩
  · exfalso
    rcases hyv with hyv | hyv
    · omega
    · rw [no'] at hyv; cases hyv

/-- **`written_new` at any place**, for a node no carried word is (`nc`). -/
theorem placed_new (R : Reads) {s : opt_verify.seg.Segment} {ar1 ar' : Arena} {st st' : MState}
    {step : U32} {results terms : Slice U32} {stp : opt_verify.seg.SymStep}
    {ws : alloc.vec.Vec SegWrite} {c : alloc.vec.Vec (U32 × U8 × U32)} {arA : Arena}
    {stA st2 st3 : MState} {v : alloc.vec.Vec U32}
    (run : FinishRun s ar1 st step results terms ar' st' stp ws c arA stA st2 v st3)
    (no' : ar'.overflow = false) (ba : Below (ar1, st)) {n0 : Nat}
    (belowA : ∀ r y, RegHolds st r y → y < n0) {y : U32} (nc : ∀ e ∈ c.val, e.2.2.val ≠ y.val)
    (hy : n0 ≤ y.val) (hy1 : y.val < ar1.nodes.val.length) {A : WArena} {p : Place} (hr : Has A st' p y.val) :
    ∃ j, ∃ (hj : j < ws.val.length), WritesP A ws.val j p ∧ ws.val[j].val = y := by
  cases p with
  | reg r => exact written_new R run no' ba belowA hy hy1 hr
  | ctx off =>
    obtain ⟨j, hj, hw, hv⟩ := written_ctx run nc hr
    exact ⟨j, hj, hw, UScalar.eq_of_val_eq hv⟩

/-- **One place per new result** (`resFresh`'s): two places holding one new result after the barrier are one. -/
theorem placeOne_c (R : Reads) {s : opt_verify.seg.Segment} {ar1 ar' : Arena} {st st' : MState}
    {step : U32} {results terms : Slice U32} {stp : opt_verify.seg.SymStep}
    {ws : alloc.vec.Vec SegWrite} {c : alloc.vec.Vec (U32 × U8 × U32)} {arA : Arena}
    {stA st2 st3 : MState} {v : alloc.vec.Vec U32}
    (run : FinishRun s ar1 st step results terms ar' st' stp ws c arA stA st2 v st3)
    (no' : ar'.overflow = false) (sm : ar1.nodes.val.length ≤ 4294967295) (ba : Below (ar1, st))
    {n0 : Nat} (belowA : ∀ r y, RegHolds st r y → y < n0)
    (nd : ∀ m1 m2 (h1 : m1 < results.val.length) (h2 : m2 < results.val.length),
      results.val[m1] = results.val[m2] → n0 ≤ results.val[m1].val → m1 = m2)
    {y : U32} (nc : ∀ e ∈ c.val, e.2.2.val ≠ y.val) (hy : n0 ≤ y.val) (hy1 : y.val < ar1.nodes.val.length)
    {A : WArena} {p p' : Place} (hr : Has A st' p y.val) (hr' : Has A st' p' y.val) : p = p' := by
  obtain ⟨j1, hj1, hw1, hv1⟩ := placed_new R run no' ba belowA nc hy hy1 hr
  obtain ⟨j2, hj2, hw2, hv2⟩ := placed_new R run no' ba belowA nc hy hy1 hr'
  obtain ⟨k, mono⟩ := run.2.2.2.2.2.2.2.2.2.2.1
  have hnn : ws.val[j1].val ≠ ssa_sym.sym.NONE := by
    intro hn
    rw [hv1] at hn
    have : y.val = 4294967295 := by rw [hn]; exact BeamcProofs.CertCheck.Coh.none_val
    omega
  have hj := mono.inj (P := fun t => n0 ≤ t.val) nd hj1 hj2 hnn
    (by show n0 ≤ ws.val[j1].val.val; rw [hv1]; exact hy) (by rw [hv1, hv2])
  subst hj
  exact hw1.inj hw2

/-! ## The composer's words -/

/-- **The composer's words `fz`** at a barrier: on a node the event's results made (`[|ar|, |ar1|)`),
the word a place holding it has after the call (`cx`: the address of `ctx`); nothing elsewhere. -/
noncomputable def fzOf (ar ar1 ar2 : Arena) (st2 : MState) (cx : BitVec 64) (R' : Reads) : Nat → Option (BitVec 64) :=
  open Classical in fun x =>
    if ar.nodes.val.length ≤ x ∧ x < ar1.nodes.val.length then
      (if h : ∃ p, Has (wArena ar2) st2 p x then some ((Classical.choose h).word cx R') else none)
    else none

/-- **`fzNew`** (`EventBarrier.CPrem`): `fzOf` is only on the event's new result nodes. -/
theorem fzNew_of (ar ar1 ar2 : Arena) (st2 : MState) (cx : BitVec 64) (R' : Reads) :
    ∀ x w, fzOf ar ar1 ar2 st2 cx R' x = some w →
      ar.nodes.val.length ≤ x ∧ x < ar1.nodes.val.length := by
  intro x w h
  unfold fzOf at h
  split at h
  · rename_i hx; exact hx
  · cases h

/-- `fzOf` at a new result a place holds is that place's word, when one place holds it. -/
theorem fzOf_place {ar ar1 ar2 : Arena} {st2 : MState} {cx : BitVec 64} {R' : Reads} {p : Place} {y : Nat}
    (hy : ar.nodes.val.length ≤ y ∧ y < ar1.nodes.val.length) (hr : Has (wArena ar2) st2 p y)
    (one : ∀ p', Has (wArena ar2) st2 p' y → p' = p) :
    fzOf ar ar1 ar2 st2 cx R' y = some (p.word cx R') := by
  have hex : ∃ p, Has (wArena ar2) st2 p y := ⟨p, hr⟩
  unfold fzOf
  rw [if_pos hy, dif_pos hex]
  exact congrArg (fun q : Place => some (q.word cx R')) (one _ (Classical.choose_spec hex))

/-! ## `resFresh` and `resPin` -/

/-- A result of the event is one of its paired values or a new node, and the new ones are distinct. -/
theorem res_new_nodup {ar ar1 : Arena} {nres : Std.Usize} {vals res : alloc.vec.Vec U32}
    (hl : certcheck_mach.path_check.tgt_event_loop1 ar nres (alloc.vec.Vec.new U32) vals 0#usize =
      ok (ar1, res)) (no1 : ar1.overflow = false)
    (valsLt : ∀ t ∈ vals.val, t.val < ar.nodes.val.length) :
    ∀ m1 m2 (h1 : m1 < res.val.length) (h2 : m2 < res.val.length),
      res.val[m1] = res.val[m2] → ar.nodes.val.length ≤ res.val[m1].val → m1 = m2 := by
  intro m1 m2 h1 h2 he hn
  rcases BeamcProofs.CertCheck.TgtBarrier.loop1_shape hl with heq | hnew
  · exfalso
    have hm : res.val[m1] ∈ vals.val := heq ▸ List.getElem_mem h1
    have := valsLt _ hm
    omega
  · exact (List.Nodup.getElem_inj_iff (hnew.2 no1)).mp he

set_option maxHeartbeats 1000000 in
/-- **`resFresh`** (`gcMach_of_barrier`'s premise, at the composer's pins): a `Fresh` result a place holds after the
collecting barrier is pinned to that place's word after the call. `hl`: the event's results
(`BarParts`), `valsVal`: BAR-TERMS-FRESH. -/
theorem resFresh_of (R R' : Reads) (cx : BitVec 64) {s : opt_verify.seg.Segment} {ar ar1 ar' arB : Arena}
    {st st' : MState} {step : U32} {vals res terms : alloc.vec.Vec U32} {nres : Std.Usize}
    {stp : opt_verify.seg.SymStep}
    {ws : alloc.vec.Vec SegWrite} {c : alloc.vec.Vec (U32 × U8 × U32)} {arA : Arena}
    {stA st2 st3 : MState} {v : alloc.vec.Vec U32}
    (run : FinishRun s ar1 st step (alloc.vec.Vec.deref res) (alloc.vec.Vec.deref terms) ar' st' stp
      ws c arA stA st2 v st3)
    {lits : certcheck_word.Lits} {roots sv : Slice opt_verify.seg.Loc} {stB : MState}
    (out : BoundaryOut R lits ar1 st roots sv true c true arB stB arA stA)
    (hl : certcheck_mach.path_check.tgt_event_loop1 ar nres (alloc.vec.Vec.new U32) vals 0#usize =
      ok (ar1, res))
    (valsVal : ∀ t ∈ vals.val, ∃ k, ar.nodes.val[t.val]? = some (.Val k))
    (ba : Below (ar, st)) (no' : ar'.overflow = false) (sm : ar1.nodes.val.length ≤ 4294967295)
    (no1 : ar1.overflow = false) (gB : BeamcProofs.CertCheck.AddSound.Grows ar1 arB)
    {npin : Nat → Option (BitVec 64)} {ρ : Nat → BitVec 64}
    (pn : BeamcProofs.CertCheck.Walk.Pinned npin ar.nodes.val.length ρ) :
    ∀ p, ∀ y ∈ (alloc.vec.Vec.deref res).val, Has (wArena arB) st' p y.val → ∀ k,
      (wArena arB)[y.val]? = some (.Fresh k) →
      (npin y.val).or (fzOf ar ar1 ar' st' cx R' y.val) = some (p.word cx R') := by
  intro p y hres hr k hk
  have l1 := BeamcProofs.CertCheck.TgtBarrier.loop1_spec hl rfl
  have hres' : y ∈ res.val := by simpa [BeamcProofs.Ssa.deref_val] using hres
  have valsLt : ∀ t ∈ vals.val, t.val < ar.nodes.val.length := fun t ht => by
    obtain ⟨k', hk'⟩ := valsVal t ht
    exact (List.getElem?_eq_some_iff.mp hk').1
  have new : ar.nodes.val.length ≤ y.val ∧ y.val < ar1.nodes.val.length := by
    rcases l1.2.2.2 _ hres' with hv | hn
    · exfalso
      obtain ⟨k', hk'⟩ := valsVal _ hv
      have hB := BeamcProofs.CertCheck.AddSound.prefix_getElem? (l1.1.trans gB.1) hk'
      rw [BeamcProofs.CertCheck.SegStep.wArena_plain hB (by simp [decodeLeaf])] at hk
      simp [ofExtracted] at hk
    · exact hn no1
  have hnp : npin y.val = none := by
    cases hp : npin y.val with
    | none => rfl
    | some w =>
      have := (pn _ _ hp).1
      omega
  have ba1 : Below (ar1, st) :=
    ⟨ba.1, fun r x hr => lt_of_lt_of_le (ba.2.1 r x hr) l1.1.length_le,
      ba.2.2.imp id fun hf => lt_of_lt_of_le hf l1.1.length_le⟩
  have nd := res_new_nodup hl no1 valsLt
  have noB : arB.overflow = false ∧ arB.nodes.val <+: ar'.nodes.val := by
    obtain ⟨-, -, -, -, ⟨fgA, -⟩, -⟩ := run
    obtain ⟨vv, T, G, Z, Mv, Pa, C, -, -, -, -, -, -, fgB, -⟩ := out
    exact ⟨no_back fgB.2.1 (no_back fgA.2.1 no'), fgB.1.trans fgA.1⟩
  have nc : ∀ k', (wArena arB)[y.val]? ≠ some (.Csr k') := fun k' hk' => by rw [hk] at hk'; cases hk'
  have noA : arA.overflow = false := by
    obtain ⟨-, -, -, -, ⟨fgA, -⟩, -⟩ := run
    exact no_back fgA.2.1 no'
  have hyB : y.val < arB.nodes.val.length := by
    have := (List.getElem?_eq_some_iff.mp hk).1
    simpa [wArena] using this
  have ncar := carry_ne out noB.1 noA hyB (.inr ⟨k, hk⟩) nc
  have hr2 := hr.mono (wArena_prefix noB.2)
  rw [hnp, Option.none_or]
  refine fzOf_place new hr2 fun p' hr' => ?_
  exact placeOne_c R run no' sm ba1 (n0 := ar.nodes.val.length) (fun r x h => ba.2.1 r x h)
    (by simpa [BeamcProofs.Ssa.deref_val] using nd) ncar new.1 new.2 hr' hr2

/-- **A result that is a value node is pending** at the event: it is one of the paired values, whose
`bar_res` entry's step the walk has not passed (`once`, BAR-STEP-ONCE). -/
theorem resPend {ps : certcheck_mach.path_check.P} {ar ar1 arB : Arena} {step : U32}
    {vals res : alloc.vec.Vec U32}
    (hv : vals.val = [] ∨ ∃ e ∈ ps.bar_res.val, e.1 = step ∧ e.2 = vals)
    (l1 : BeamcProofs.CertCheck.TgtBarrier.L1Inv ar vals.val ar1 res.val)
    (once : ∀ b ∈ ps.bars.val, b.step ≠ step) (no1 : ar1.overflow = false)
    (gB : BeamcProofs.CertCheck.AddSound.Grows ar1 arB) {y : U32} (hy : y ∈ res.val)
    {k : U32} (hk : (wArena arB)[y.val]? = some (.Val k)) : Pend ps y.val := by
  rcases l1.2.2.2 y hy with hin | hnew
  · rcases hv with h0 | ⟨e, he, hs, rfl⟩
    · rw [h0] at hin; cases hin
    · exact ⟨e, he, fun b hb hbe => once b hb (hbe.trans hs), y, hin, rfl⟩
  · exfalso
    obtain ⟨lo, hi⟩ := hnew no1
    have hn : ar1.nodes.val[y.val]? = some ar1.nodes.val[y.val] := List.getElem?_eq_getElem hi
    obtain ⟨f, hf⟩ := l1.2.2.1 no1 y.val _ lo hn
    rw [hf] at hn
    rw [BeamcProofs.CertCheck.SegStep.wArena_plain
      (BeamcProofs.CertCheck.AddSound.prefix_getElem? gB.1 hn) (by simp [decodeLeaf])] at hk
    simp [ofExtracted] at hk

/-- **`resPin`** (`gcMach_of_barrier`'s premise, at the composer's pins), for every lane: a paired
result a place holds after the barrier is pinned to that place's word after the call. Named
premise `pwRet`: the prophecy word is what the call left there. -/
theorem resPin_of {pw npin fz : Nat → Option (BitVec 64)} {ps : certcheck_mach.path_check.P}
    {ar ar1 arB : Arena} {st' : MState} {step : U32} {vals res : alloc.vec.Vec U32} {cx : BitVec 64} {R' : Reads}
    (hv : vals.val = [] ∨ ∃ e ∈ ps.bar_res.val, e.1 = step ∧ e.2 = vals)
    (l1 : BeamcProofs.CertCheck.TgtBarrier.L1Inv ar vals.val ar1 res.val)
    (once : ∀ b ∈ ps.bars.val, b.step ≠ step) (no1 : ar1.overflow = false)
    (gB : BeamcProofs.CertCheck.AddSound.Grows ar1 arB)
    {arP : Arena} (prePB : arP.nodes.val <+: arB.nodes.val) (pp : PendPinned pw arP ps npin)
    (pwRet : ∀ p y k w, Has (wArena arB) st' p y → Pend ps y → ValAt arP y k → pw k = some w →
      p.word cx R' = w) :
    ∀ p, ∀ y ∈ (alloc.vec.Vec.deref res).val, Has (wArena arB) st' p y.val → ∀ k,
      (wArena arB)[y.val]? = some (.Val k) →
      (npin y.val).or (fz y.val) = some (p.word cx R') := by
  intro p y hres hr k hk
  have hres' : y ∈ res.val := by simpa [BeamcProofs.Ssa.deref_val] using hres
  have hp := resPend hv l1 once no1 gB hres' hk
  exact BeamcProofs.CertCheck.EventBarrier.resPin_pend pp hp
    (fun j hj => by
      have := BeamcProofs.CertCheck.SegStep.wArena_plain
        (BeamcProofs.CertCheck.AddSound.prefix_getElem? prePB hj) (by simp [decodeLeaf])
      rw [hk] at this; cases this)
    fun k w hk hw => pwRet p _ k w hr hp hk hw

end BeamcProofs.CertCheck.BarResPin
