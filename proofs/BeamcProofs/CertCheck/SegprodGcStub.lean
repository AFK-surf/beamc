import BeamcProofs.CertCheck.SegprodGcInline

/-!
# E2 T6, the cold Gc stub (G7)

`segprod`'s `jcc` on a jump into a cold stub (`segprod.rs` `jcc`, `stub_at`, `heap_room`): one
clobber step (`push_rt_clobbers`, keeping the stub's saved registers, or the argument registers
for a stub with no safepoint), then one `Gc{stub.sp, roots, kept, room}` step with no writes, taken
on every path (the hot path skips the stub: an over-approximation). This file states what that
arm produces (producer side, `e2_gcStubProd`):

* the roots and kept registers: with no safepoint (`stub.sp = NONE`), `gc_roots(NONE)` (the
  argument registers) and nothing kept; otherwise (`stub_roots`) a saved register is a root when
  its save slot is a `StackSlot` root of the stub's row and kept otherwise (an unboxed scalar: the
  restore reloads it unchanged), then every register root of `gc_roots(stub.sp)` the stub does not
  save (its slot roots are dropped: the stub's restores reload the saved registers);
* the room (`heap_room`): nonzero only for a `GcAlloc` stub after the inline heap check
  `Lea t, [heap + n]; Load l, [ctx + HEAP_LIMIT]; CmpRR t, l; Jcc Ugt`, with `n` the words the
  stub asks for times 8 (L1's E2-ROOM).
-/

namespace BeamcProofs.CertCheck.SegprodGcStub

open Aeneas Aeneas.Std Result
open BeamcCore.CertCheck
open BeamcProofs.Ssa (bind_eq_ok loop_ind vidx_ok sidx_ok push_ok add1_ok spec_iff_ok)
open BeamcProofs.CertCheck.SegprodSound
open BeamcProofs.CertCheck.SegprodGcInline


/-! ## The roots and kept registers of a stub with a safepoint (`stub_roots`) -/

/-- `has_u32 s x = ok false`: `x` is not in `s`. -/
theorem has_u32_false {s : Slice U32} {x : U32}
    (h : mach_verify.segprod.has_u32 s x = ok false) : x ∉ s.val := by
  unfold mach_verify.segprod.has_u32 mach_verify.segprod.has_u32_loop at h
  refine loop_ind _ (fun st => s.val.length - st.2.val)
    (fun st => st.2.val ≤ s.val.length ∧
      (st.1 = false → ∀ k (hk : k < st.2.val) (hk' : k < s.val.length), s.val[k] ≠ x))
    (fun b => b = false → x ∉ s.val) ?_ _ _
    ⟨by simp, fun _ k hk => by simp at hk⟩ h rfl
  rintro ⟨found, i⟩ ⟨hi, hf⟩
  simp only at hi hf ⊢
  constructor
  · intro b hb
    unfold mach_verify.segprod.has_u32_loop.body at hb
    dsimp only at hb
    split at hb
    · obtain ⟨_, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
      obtain ⟨_, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
      obtain ⟨_, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
      simp at hb
    · rename_i hn
      have := Result.ok_injective hb
      simp only [ControlFlow.done.injEq] at this
      subst this
      intro hb0 hmem
      obtain ⟨k, hk, hkx⟩ := List.getElem_of_mem hmem
      have hil : i.val = s.val.length := by
        have : ¬ i.val < s.val.length := by simpa using hn
        omega
      exact hf hb0 k (by omega) hk hkx
  · intro x' hx
    unfold mach_verify.segprod.has_u32_loop.body at hx
    dsimp only at hx
    split at hx
    · rename_i hlt
      have hlt' : i.val < s.val.length := by simpa using hlt
      obtain ⟨y, hy, hx⟩ := (bind_eq_ok _ _ _).mp hx
      obtain ⟨_, rfl⟩ := sidx_ok _ _ _ hy
      obtain ⟨f1, hf1, hx⟩ := (bind_eq_ok _ _ _).mp hx
      obtain ⟨i3, hi3, hx⟩ := (bind_eq_ok _ _ _).mp hx
      have := Result.ok_injective hx
      simp only [ControlFlow.cont.injEq] at this
      subst this
      have e := add1_ok _ _ hi3
      refine ⟨⟨by simp only; omega, ?_⟩, by simp only; omega⟩
      simp only
      intro hf0 k hk hk'
      split at hf1
      · obtain rfl := Result.ok_injective hf1
        simp at hf0
      · rename_i hne
        obtain rfl := Result.ok_injective hf1
        rcases Nat.lt_or_ge k i.val with hlt2 | hge
        · exact hf hf0 k hlt2 hk'
        · have : k = i.val := by omega
          subst this
          exact hne
    · simp at hx

/-- A root of a stub with a safepoint that the stub saves: the `i`-th saved register, its save slot
a `StackSlot` root of the stub's row. -/
def SavedRoot (mf : BeamcCore.Mach.mach.PhysMachFunction) (sp : U32) (regs : List U32)
    (slots : List I32) (l : opt_verify.seg.Loc) : Prop :=
  ∃ i, ∃ h1 : i < regs.length, ∃ h2 : i < slots.length,
    l = .Reg regs[i] ∧ mach_verify.segprod.slot_root mf sp slots[i] = ok true

/-- A kept location of a stub with a safepoint: the `i`-th saved register, its save slot not a
`StackSlot` root of the stub's row (so the collection leaves the slot, and the restore gives back
the register unchanged). -/
def SavedKept (mf : BeamcCore.Mach.mach.PhysMachFunction) (sp : U32) (regs : List U32)
    (slots : List I32) (l : opt_verify.seg.Loc) : Prop :=
  ∃ i, ∃ h1 : i < regs.length, ∃ h2 : i < slots.length,
    l = .Reg regs[i] ∧ mach_verify.segprod.slot_root mf sp slots[i] = ok false

/-- `stub_roots`'s loop 0: every root is a `SavedRoot`, every kept location a `SavedKept`. -/
theorem stub_roots_loop0_spec {mf : BeamcCore.Mach.mach.PhysMachFunction} {sp : U32}
    {v : alloc.vec.Vec U32} {v1 : alloc.vec.Vec I32} {more : alloc.vec.Vec opt_verify.seg.Loc}
    {y : alloc.vec.Vec opt_verify.seg.Loc × alloc.vec.Vec opt_verify.seg.Loc × Bool}
    (h : mach_verify.segprod.stub_roots_loop0 mf sp v v1 more (alloc.vec.Vec.new _)
      (alloc.vec.Vec.new _) false 0#usize = ok y) :
    (∀ l ∈ y.1.val, SavedRoot mf sp v.val v1.val l) ∧ (∀ l ∈ y.2.1.val, SavedKept mf sp v.val v1.val l) := by
  unfold mach_verify.segprod.stub_roots_loop0 at h
  refine loop_ind _ (fun x => v.val.length - x.2.2.2.val)
    (fun x => (∀ l ∈ x.1.val, SavedRoot mf sp v.val v1.val l) ∧
      (∀ l ∈ x.2.1.val, SavedKept mf sp v.val v1.val l))
    (fun y => (∀ l ∈ y.1.val, SavedRoot mf sp v.val v1.val l) ∧
      (∀ l ∈ y.2.1.val, SavedKept mf sp v.val v1.val l)) ?_ _ _ ⟨by simp, by simp⟩ h
  rintro ⟨rs1, kept1, bad1, i⟩ ⟨hrs, hk⟩
  simp only at hrs hk ⊢
  constructor
  · intro y hy
    unfold mach_verify.segprod.stub_roots_loop0.body at hy
    simp only [alloc.vec.Vec.len] at hy
    split at hy
    · obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
      obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
      obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
      obtain ⟨⟨_, _, _⟩, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
      obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
      simp at hy
    · have := Result.ok_injective hy
      simp only [ControlFlow.done.injEq] at this
      subst this
      exact ⟨hrs, hk⟩
  · intro x' hx
    unfold mach_verify.segprod.stub_roots_loop0.body at hx
    simp only [alloc.vec.Vec.len] at hx
    split at hx
    · rename_i hlt
      obtain ⟨r, hr, hx⟩ := (bind_eq_ok _ _ _).mp hx
      obtain ⟨hi1, rfl⟩ := vidx_ok _ _ _ hr
      obtain ⟨o, ho, hx⟩ := (bind_eq_ok _ _ _).mp hx
      obtain ⟨hi2, rfl⟩ := vidx_ok _ _ _ ho
      obtain ⟨b, hb, hx⟩ := (bind_eq_ok _ _ _).mp hx
      obtain ⟨⟨rs2, kept2, bad2⟩, ht, hx⟩ := (bind_eq_ok _ _ _).mp hx
      obtain ⟨i4, hi4, hx⟩ := (bind_eq_ok _ _ _).mp hx
      have := Result.ok_injective hx
      simp only [ControlFlow.cont.injEq] at this
      subst this
      have e := add1_ok _ _ hi4
      refine ⟨?_, by simp only; omega⟩
      simp only
      cases b with
      | true =>
        simp only [↓reduceIte] at ht
        obtain ⟨w, hw, ht⟩ := (bind_eq_ok _ _ _).mp ht
        have e2 := Result.ok_injective ht
        simp only [Prod.mk.injEq] at e2
        obtain ⟨rfl, rfl, rfl⟩ := e2
        refine ⟨fun l hl => ?_, hk⟩
        rw [push_ok _ _ _ hw] at hl
        rcases List.mem_append.mp hl with hl | hl
        · exact hrs l hl
        · simp only [List.mem_singleton] at hl
          subst hl
          exact ⟨i.val, hi1, hi2, rfl, hb⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at ht
        obtain ⟨b1, -, ht⟩ := (bind_eq_ok _ _ _).mp ht
        obtain ⟨⟨v2, b2⟩, hv, ht⟩ := (bind_eq_ok _ _ _).mp ht
        have e2 := Result.ok_injective ht
        simp only [Prod.mk.injEq] at e2
        obtain ⟨rfl, rfl, rfl⟩ := e2
        refine ⟨hrs, fun l hl => ?_⟩
        cases b1 with
        | true =>
          simp only [↓reduceIte] at hv
          have e3 := Result.ok_injective hv
          simp only [Prod.mk.injEq] at e3
          obtain ⟨rfl, -⟩ := e3
          exact hk l hl
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at hv
          obtain ⟨w, hw, hv⟩ := (bind_eq_ok _ _ _).mp hv
          have e3 := Result.ok_injective hv
          simp only [Prod.mk.injEq] at e3
          obtain ⟨rfl, -⟩ := e3
          rw [push_ok _ _ _ hw] at hl
          rcases List.mem_append.mp hl with hl | hl
          · exact hk l hl
          · simp only [List.mem_singleton] at hl
            subst hl
            exact ⟨i.val, hi1, hi2, rfl, hb⟩
    · simp at hx

/-- `stub_roots`'s loop 1: it adds only register roots of `more` the stub does not save. -/
theorem stub_roots_loop1_spec {v : alloc.vec.Vec U32} {more rs y : alloc.vec.Vec opt_verify.seg.Loc}
    {P : opt_verify.seg.Loc → Prop} (h0 : ∀ l ∈ rs.val, P l)
    (h : mach_verify.segprod.stub_roots_loop1 v more rs 0#usize = ok y) :
    ∀ l ∈ y.val, P l ∨ (l ∈ more.val ∧ ∃ r, l = .Reg r ∧ r ∉ v.val) := by
  unfold mach_verify.segprod.stub_roots_loop1 at h
  refine loop_ind _ (fun x => more.val.length - x.2.val)
    (fun x => ∀ l ∈ x.1.val, P l ∨ (l ∈ more.val ∧ ∃ r, l = .Reg r ∧ r ∉ v.val))
    (fun y => ∀ l ∈ y.val, P l ∨ (l ∈ more.val ∧ ∃ r, l = .Reg r ∧ r ∉ v.val)) ?_ _ _
    (fun l hl => .inl (h0 l hl)) h
  rintro ⟨rs1, j⟩ hx
  simp only at hx ⊢
  constructor
  · intro y hy
    unfold mach_verify.segprod.stub_roots_loop1.body at hy
    simp only [alloc.vec.Vec.len] at hy
    split at hy
    · obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
      obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
      obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
      simp at hy
    · have := Result.ok_injective hy
      simp only [ControlFlow.done.injEq] at this
      subst this
      exact hx
  · intro x' hxs
    unfold mach_verify.segprod.stub_roots_loop1.body at hxs
    simp only [alloc.vec.Vec.len] at hxs
    split at hxs
    · rename_i hlt
      have hlt' : j.val < more.val.length := by simpa using hlt
      obtain ⟨l, hl, hxs⟩ := (bind_eq_ok _ _ _).mp hxs
      obtain ⟨_, rfl⟩ := vidx_ok _ _ _ hl
      have lmem : more.val[j.val] ∈ more.val := List.getElem_mem hlt'
      generalize more.val[j.val] = lv at lmem hxs
      obtain ⟨rs2, hrs2, hxs⟩ := (bind_eq_ok _ _ _).mp hxs
      obtain ⟨j1, hj, hxs⟩ := (bind_eq_ok _ _ _).mp hxs
      have := Result.ok_injective hxs
      simp only [ControlFlow.cont.injEq] at this
      subst this
      have e := add1_ok _ _ hj
      refine ⟨?_, by simp only; omega⟩
      simp only
      cases lv with
      | Reg r =>
        simp only at hrs2
        obtain ⟨b, hb, hrs2⟩ := (bind_eq_ok _ _ _).mp hrs2
        cases b with
        | true =>
          simp only [↓reduceIte] at hrs2
          obtain rfl := Result.ok_injective hrs2
          exact hx
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at hrs2
          obtain ⟨b1, -, hrs2⟩ := (bind_eq_ok _ _ _).mp hrs2
          cases b1 with
          | true =>
            simp only [↓reduceIte] at hrs2
            obtain rfl := Result.ok_injective hrs2
            exact hx
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at hrs2
            intro l' hl'
            rw [push_ok _ _ _ hrs2] at hl'
            rcases List.mem_append.mp hl' with hl' | hl'
            · exact hx l' hl'
            · simp only [List.mem_singleton] at hl'
              subst hl'
              have hn := has_u32_false hb
              rw [BeamcProofs.Ssa.deref_val] at hn
              exact .inr ⟨lmem, r, rfl, hn⟩
      | Mem a w =>
        simp only at hrs2
        obtain rfl := Result.ok_injective hrs2
        exact hx
      | Flags =>
        simp only at hrs2
        obtain rfl := Result.ok_injective hrs2
        exact hx
    · simp at hxs

/-- **The roots of a cold stub with a safepoint**: each a saved register whose save slot is a
`StackSlot` root of the stub's row (`SavedRoot`), or a register root of `gc_roots(stub.sp)` the
stub does not save. -/
def StubRoots (mf : BeamcCore.Mach.mach.PhysMachFunction) (stub : mach_verify.segprod.Stub)
    (more roots : List opt_verify.seg.Loc) : Prop :=
  ∀ l ∈ roots, SavedRoot mf stub.sp stub.regs.val stub.slots.val l ∨
    (l ∈ more ∧ ∃ r, l = .Reg r ∧ r ∉ stub.regs.val)

/-- **The kept registers of a cold stub with a safepoint**: saved registers whose save slot is
not a root (`SavedKept`: the restore reloads each unchanged). -/
def StubKept (mf : BeamcCore.Mach.mach.PhysMachFunction) (stub : mach_verify.segprod.Stub)
    (kept : List opt_verify.seg.Loc) : Prop :=
  ∀ l ∈ kept, SavedKept mf stub.sp stub.regs.val stub.slots.val l

theorem stub_roots_spec {p : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {ar ar' : XA} {stub : mach_verify.segprod.Stub} {s : I64}
    {roots kept : alloc.vec.Vec opt_verify.seg.Loc}
    (h : mach_verify.segprod.stub_roots p mf ar stub s = ok (.Ok (roots, kept), ar')) :
    ∃ more : alloc.vec.Vec opt_verify.seg.Loc,
      mach_verify.segprod.gc_roots p mf ar stub.sp s = ok (more, ar') ∧
      StubRoots mf stub more.val roots.val ∧ StubKept mf stub kept.val := by
  unfold mach_verify.segprod.stub_roots at h
  obtain ⟨⟨more, ar1⟩, hg, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨⟨rs, kept1, bad⟩, h0, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨rs1, h1, h⟩ := (bind_eq_ok _ _ _).mp h
  cases bad with
  | true => simp at h
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    have e := Result.ok_injective h
    simp only [Prod.mk.injEq, core.result.Result.Ok.injEq] at e
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := e
    obtain ⟨hR, hK⟩ := stub_roots_loop0_spec h0
    exact ⟨more, hg, stub_roots_loop1_spec hR h1, hK⟩

/-! ## The arm -/

set_option hygiene false in
/-- The tail of `jcc`'s stub arm (link, then the back edge or a `Goto`) returns the arena `ar1`
unchanged: `h` is that tail equal to `ok (_, _, ar', ...)`; closes `ar1 = ar'`. -/
macro "stub_tail_ar" : tactic => `(tactic| (
  obtain ⟨⟨_, _⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  split at h
  · split at h
    · obtain ⟨⟨_, _⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
      split at h
      · obtain ⟨⟨_, _⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
        exact congrArg (fun x => x.2.2.1) (Result.ok_injective h)
      · obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
        exact congrArg (fun x => x.2.2.1) (Result.ok_injective h)
    · obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
      split at h <;> exact congrArg (fun x => x.2.2.1) (Result.ok_injective h)
  · obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
    split at h <;> exact congrArg (fun x => x.2.2.1) (Result.ok_injective h)))

theorem clone_u32_ok (v : alloc.vec.Vec U32) : alloc.vec.CloneVec.clone core.clone.CloneU32 v = ok v := by
  obtain ⟨slice, copied, same⟩ := (spec_iff_ok _ _).mp
    (Slice.clone_spec (s := v.slice) (clone := core.clone.CloneU32.clone) (fun _ _ => rfl))
  subst slice
  unfold alloc.vec.CloneVec.clone
  change Std.bind (Slice.clone core.clone.CloneU32.clone v.slice) _ = _
  rw [copied, bind_ok]

/-- **E2 T6, the cold stub (producer side)**: `jcc` on a jump into a stub pushes the clobber step
(keeping the stub's saved registers, or the argument registers for a stub with no safepoint)
and then the stub's `Gc{stub.sp, roots, kept, room}` step with no writes. With no safepoint the
roots are `gc_roots(NONE)` and nothing is kept; with one, `stub_roots` gives them (`StubRoots`,
`StubKept` over `gc_roots(stub.sp)`). -/
theorem e2_gcStubProd {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {ar ar' : XA} {pos : Usize} {s : I64} {cond : beamc_core.mach.Cond} {label : U32}
    {onPath : alloc.vec.Vec U32} {first prev first' prev' : U32}
    {sub sub' : alloc.vec.Vec mach_verify.segprod.Task} {op : mach_verify.segprod.Op}
    {stub : mach_verify.segprod.Stub}
    (hs : mach_verify.segprod.stub_at p mf label = ok (some stub))
    (h : mach_verify.segprod.jcc p mf ar pos s cond label onPath first prev sub =
      ok (.Ok op, p', ar', first', prev', sub')) :
    ∃ (keep : Slice U32) (p1 : mach_verify.segprod.Prod) (f1 pv1 : U32) (room : U32)
      (roots kept : alloc.vec.Vec opt_verify.seg.Loc) (g : U32) (p2 : mach_verify.segprod.Prod),
      mach_verify.segprod.push_rt_clobbers p first prev keep = ok (.Ok (), p1, f1, pv1) ∧
      (stub.sp = opt_verify.seg.NONE → ∃ args, mach_verify.segprod.arg_regs p = ok args ∧
        keep = alloc.vec.Vec.deref args) ∧
      (stub.sp ≠ opt_verify.seg.NONE → keep.val = stub.regs.val) ∧
      mach_verify.segprod.heap_room p1 mf pos stub = ok room ∧
      mach_verify.segprod.push_step p1 (.Gc stub.sp roots kept room)
        (alloc.vec.Vec.new _) = ok (.Ok g, p2) ∧
      (stub.sp = opt_verify.seg.NONE →
        mach_verify.segprod.gc_roots p mf ar opt_verify.seg.NONE s = ok (roots, ar') ∧
        kept.val = []) ∧
      (stub.sp ≠ opt_verify.seg.NONE → ∃ more : alloc.vec.Vec opt_verify.seg.Loc,
        mach_verify.segprod.gc_roots p mf ar stub.sp s = ok (more, ar') ∧
        StubRoots mf stub more.val roots.val ∧ StubKept mf stub kept.val) := by
  unfold mach_verify.segprod.jcc at h
  rw [hs] at h
  simp only [bind_ok] at h
  by_cases hn : stub.sp = opt_verify.seg.NONE
  · rw [if_pos hn] at h
    obtain ⟨⟨roots, ar1⟩, hg, h⟩ := (bind_eq_ok _ _ _).mp h
    rw [if_pos hn] at h
    obtain ⟨args, ha, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨⟨r, p1, f1, pv1⟩, hc, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨cf, hcf, h⟩ := (bind_eq_ok _ _ _).mp h
    cases r with
    | Err e =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf
      have hcf' := Result.ok_injective hcf; subst hcf'
      simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
    | Ok u =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf
      have hcf' := Result.ok_injective hcf; subst hcf'
      simp only at h
      obtain ⟨room, hroom, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨⟨r1, p2⟩, hp, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨cf1, hcf1, h⟩ := (bind_eq_ok _ _ _).mp h
      cases r1 with
      | Err e =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf1
        have hcf' := Result.ok_injective hcf1; subst hcf'
        simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
      | Ok g =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf1
        have hcf' := Result.ok_injective hcf1; subst hcf'
        simp only at h
        have har : ar1 = ar' := by stub_tail_ar
        subst har
        exact ⟨_, p1, f1, pv1, room, roots, alloc.vec.Vec.new _, g, p2, hc,
          fun _ => ⟨args, ha, rfl⟩, fun h' => absurd hn h', hroom, hp,
          fun _ => ⟨hg, rfl⟩, fun h' => absurd hn h'⟩
  · rw [if_neg hn] at h
    obtain ⟨⟨rr, ar1⟩, hsr, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨cf0, hcf0, h⟩ := (bind_eq_ok _ _ _).mp h
    cases rr with
    | Err e =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf0
      have hcf' := Result.ok_injective hcf0; subst hcf'
      simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
    | Ok rk =>
      obtain ⟨roots, kept⟩ := rk
      simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf0
      have hcf' := Result.ok_injective hcf0; subst hcf'
      simp only at h
      rw [if_neg hn] at h
      obtain ⟨keep, hk, h⟩ := (bind_eq_ok _ _ _).mp h
      have hkv : keep.val = stub.regs.val := by
        rw [clone_u32_ok] at hk
        rw [← Result.ok_injective hk]
      obtain ⟨⟨r, p1, f1, pv1⟩, hc, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨cf, hcf, h⟩ := (bind_eq_ok _ _ _).mp h
      cases r with
      | Err e =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf
        have hcf' := Result.ok_injective hcf; subst hcf'
        simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
      | Ok u =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf
        have hcf' := Result.ok_injective hcf; subst hcf'
        simp only at h
        obtain ⟨room, hroom, h⟩ := (bind_eq_ok _ _ _).mp h
        obtain ⟨⟨r1, p2⟩, hp, h⟩ := (bind_eq_ok _ _ _).mp h
        obtain ⟨cf1, hcf1, h⟩ := (bind_eq_ok _ _ _).mp h
        cases r1 with
        | Err e =>
          simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf1
          have hcf' := Result.ok_injective hcf1; subst hcf'
          simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
        | Ok g =>
          simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf1
          have hcf' := Result.ok_injective hcf1; subst hcf'
          simp only at h
          have har : ar1 = ar' := by stub_tail_ar
          subst har
          obtain ⟨more, hg, hR, hK⟩ := stub_roots_spec hsr
          exact ⟨_, p1, f1, pv1, room, roots, kept, g, p2, hc, fun h' => absurd h' hn,
            fun _ => by rw [BeamcProofs.Ssa.deref_val]; exact hkv,
            hroom, hp, fun h' => absurd h' hn, fun _ => ⟨more, hg, hR, hK⟩⟩

end BeamcProofs.CertCheck.SegprodGcStub
