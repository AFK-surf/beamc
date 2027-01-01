import BeamcProofs.RouteB.E2.RtStub
import BeamcProofs.CertCheck.SegprodGcInline
import BeamcProofs.CertCheck.SegprodTrace

/-!
# E2 T6, the cold stubs: the producer side (G7, T6a)

`segprod::jcc` on a `Jcc cond L` whose target `L` is an out-of-line runtime stub (`stub_at` finds
one, `segprod.rs` `stub_at` / `jcc`): one Float clobber step (`push_rt_clobbers`, keeping the
stub's saved registers, or the argument registers for a stack growth), then one
`Gc{stub.sp, roots, kept, room}` step with no writes, then the segment end at `stub.back` or the walk
going on at `stub.back`'s position. This file states what that arm produces:

* `jcc_stub_gc`: the `Gc` step's kind exactly, its `room` the one `heap_room` computes on the
  producer's register roles, and its `roots`:
  - a stack growth (`stub.sp = NONE`): `gc_roots NONE` (`SegprodGcInline.gc_roots_args` at
    offset 0);
  - a safepoint: every root is a stub-saved register `Reg r` (`r ∈ stub.regs`) or one of the roots
    `gc_roots stub.sp` builds (`SegprodGcInline.gc_roots_row`), without the row's slots at a save slot's offset; a
    stub-saved register is a root exactly when its save slot is a stack-slot root of the row, else
    it is in `kept` (`RegSplit`; `KeptNotRow`: a `kept` register's slot is no such root).

The machine side (the stub's saves → runtime call → restores as one `GcSite`, `e2_gcStubProd`,
GCSITE-COLLECT-HOMEKEEP) is T6b.
-/

open Aeneas Aeneas.Std Result

namespace BeamcProofs.CertCheck.SegprodGcStub

open BeamcCore.CertCheck
open BeamcProofs.Ssa (bind_eq_ok loop_ind vidx_ok add1_ok)
open BeamcProofs.RouteB.E2
open BeamcProofs.CertCheck.SegprodTrace (Ext push_rt_clobbers_ext push_step_ext link_ext)
open BeamcProofs.CertCheck.SegprodGcInline (cast_usize_u32)

/-- A `Gc` step kind. -/
def IsGc (k : opt_verify.seg.StepKind) : Prop := ∃ a r kp rm, k = .Gc a r kp rm

/-- What the `jcc` stub arm leaves, with the `Gc` step's fields: the Float step `push_rt_clobbers`
pushed (at the old length of `p.steps`) has `next` the returned `prev'`, a step of kind
`Gc stub.sp roots kept room`, `room` what `heap_room` gives on `p`'s register roles. -/
def StubGc (p p' : mach_verify.segprod.Prod) (mf : BeamcCore.Mach.mach.PhysMachFunction)
    (pos : Std.Usize) (stub : mach_verify.segprod.Stub) (roots kept : alloc.vec.Vec opt_verify.seg.Loc)
    (prev' : Std.U32) : Prop :=
  ∃ q : Std.U32, q.val = p.steps.val.length ∧
    (∃ st : opt_verify.seg.SymStep, p'.steps.val[q.val]? = some st ∧
      st.kind = .Float ∧ st.next = prev') ∧
    ∃ sg : opt_verify.seg.SymStep, p'.steps.val[prev'.val]? = some sg ∧
      ∃ room, mach_verify.segprod.heap_room p mf pos stub = ok room ∧
        sg.kind = .Gc stub.sp roots kept room ∧
  ∀ j (b : opt_verify.seg.SymStep), p.steps.val.length ≤ j → p'.steps.val[j]? = some b →
    IsGc b.kind → j = prev'.val

/-- `heap_room` reads only the producer's register roles. -/
theorem heap_room_ri {p p1 : mach_verify.segprod.Prod} (hri : p1.ri = p.ri)
    (mf : BeamcCore.Mach.mach.PhysMachFunction) (pos : Std.Usize) (stub : mach_verify.segprod.Stub) :
    mach_verify.segprod.heap_room p1 mf pos stub = mach_verify.segprod.heap_room p mf pos stub := by
  have hc : ∀ t l : Std.U8,
      mach_verify.segprod.heap_check_regs p1 t l = mach_verify.segprod.heap_check_regs p t l := by
    intro t l
    unfold mach_verify.segprod.heap_check_regs
    rw [hri]
  unfold mach_verify.segprod.heap_room
  simp only [hri, hc]

theorem loc_clone (l : opt_verify.seg.Loc) : opt_verify.seg.Loc.Insts.CoreCloneClone.clone l = ok l := by
  cases l <;> simp [opt_verify.seg.Loc.Insts.CoreCloneClone.clone, bind_ok, lift,
    core.clone.impls.CloneU32.clone, core.clone.impls.CloneU8.clone]

/-! ## The roots: the stub's registers, then the safepoint's other roots -/

/-- `has_u32 v x = ok false`: `x` is not in `v`. -/
theorem has_u32_false {v : Slice Std.U32} {x : Std.U32}
    (h : mach_verify.segprod.has_u32 v x = ok false) : x ∉ v.val := by
  unfold mach_verify.segprod.has_u32 mach_verify.segprod.has_u32_loop at h
  refine loop_ind _ (fun z => v.val.length - z.2.val)
    (fun z => z.2.val ≤ v.val.length ∧ (z.1 = false → ∀ k (hk : k < z.2.val) (hk' : k < v.val.length),
      v.val[k] ≠ x))
    (fun z => z = false → x ∉ v.val) ?_ _ _ ⟨by simp, fun _ k hk => absurd hk (by simp)⟩ h rfl
  rintro ⟨fd, i⟩ ⟨hi, hI⟩
  dsimp only at hi hI ⊢
  unfold mach_verify.segprod.has_u32_loop.body
  constructor
  · intro y hy
    dsimp only at hy
    split at hy
    · obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
      obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
      obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
      simp at hy
    · rename_i hn
      have := Result.ok_injective hy
      simp only [ControlFlow.done.injEq] at this
      subst this
      intro hf hm
      obtain ⟨k, hk, hkx⟩ := List.getElem_of_mem hm
      have : ¬ i.val < v.val.length := by simpa [Slice.len] using hn
      exact hI hf k (by omega) hk hkx
  · intro z' hz
    dsimp only at hz
    split at hz
    · rename_i hlt
      have hlt' : i.val < v.val.length := by simpa [Slice.len] using hlt
      obtain ⟨y, hy, hz⟩ := (bind_eq_ok _ _ _).mp hz
      obtain ⟨_, rfl⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ hy
      obtain ⟨f1, hf1, hz⟩ := (bind_eq_ok _ _ _).mp hz
      obtain ⟨i3, hi3, hz⟩ := (bind_eq_ok _ _ _).mp hz
      have := Result.ok_injective hz
      simp only [ControlFlow.cont.injEq] at this
      subst this
      have e3 := add1_ok _ _ hi3
      refine ⟨⟨by simp only; omega, fun hf k hk hk' => ?_⟩, by simp only; omega⟩
      dsimp only at hf hk
      split at hf1
      · cases Result.ok_injective hf1; simp at hf
      · rename_i hne
        cases Result.ok_injective hf1
        by_cases hki : k = i.val
        · subst hki; exact hne
        · exact hI hf k (by omega) hk'
    · simp at hz

/-- `has_u32 v x = ok true`: `x` is in `v`. -/
theorem has_u32_true {v : Slice Std.U32} {x : Std.U32}
    (h : mach_verify.segprod.has_u32 v x = ok true) : x ∈ v.val := by
  unfold mach_verify.segprod.has_u32 mach_verify.segprod.has_u32_loop at h
  refine loop_ind _ (fun z => v.val.length - z.2.val) (fun z => z.1 = true → x ∈ v.val)
    (fun z => z = true → x ∈ v.val) ?_ _ _ (by simp) h rfl
  rintro ⟨fd, i⟩ hI
  dsimp only at hI ⊢
  unfold mach_verify.segprod.has_u32_loop.body
  constructor
  · intro y hy
    dsimp only at hy
    split at hy
    · obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
      obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
      obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
      simp at hy
    · have := Result.ok_injective hy
      simp only [ControlFlow.done.injEq] at this
      subst this
      exact hI
  · intro z' hz
    dsimp only at hz
    split at hz
    · rename_i hlt
      have hlt' : i.val < v.val.length := by simpa [Slice.len] using hlt
      obtain ⟨y, hy, hz⟩ := (bind_eq_ok _ _ _).mp hz
      obtain ⟨_, rfl⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ hy
      obtain ⟨f1, hf1, hz⟩ := (bind_eq_ok _ _ _).mp hz
      obtain ⟨i3, hi3, hz⟩ := (bind_eq_ok _ _ _).mp hz
      have := Result.ok_injective hz
      simp only [ControlFlow.cont.injEq] at this
      subst this
      have e3 := add1_ok _ _ hi3
      refine ⟨fun hf => ?_, by simp only; omega⟩
      dsimp only at hf
      split at hf1
      · rename_i heq
        first
          | (rw [← heq]; exact List.getElem_mem _)
          | (simp only [beq_iff_eq] at heq; rw [← heq]; exact List.getElem_mem _)
          | (simp_all)
      · cases Result.ok_injective hf1
        exact hI hf
    · simp at hz

/-- `stub_gc_roots`' duplicate test finds a register only when `rs` lists it. -/
theorem stub_dup_reg {rs more : alloc.vec.Vec opt_verify.seg.Loc} {j : Std.Usize} {r : Std.U32}
    (hl : ∀ h : j.val < more.val.length, more.val[j.val] = .Reg r)
    (h : mach_verify.segprod.stub_gc_roots_loop0_loop0 rs more j false 0#usize = ok true) :
    opt_verify.seg.Loc.Reg r ∈ rs.val := by
  unfold mach_verify.segprod.stub_gc_roots_loop0_loop0 at h
  refine loop_ind _ (fun z => rs.val.length - z.2.val)
    (fun z => z.1 = true → opt_verify.seg.Loc.Reg r ∈ rs.val)
    (fun y => y = true → opt_verify.seg.Loc.Reg r ∈ rs.val) ?_ _ _ (by simp) h rfl
  rintro ⟨dp, k⟩ hI
  dsimp only at hI ⊢
  unfold mach_verify.segprod.stub_gc_roots_loop0_loop0.body
  constructor
  · intro y hy
    dsimp only at hy
    split at hy
    · obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
      obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
      obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
      obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
      obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
      simp at hy
    · have := Result.ok_injective hy
      simp only [ControlFlow.done.injEq] at this
      subst this
      exact hI
  · intro z' hz
    dsimp only at hz
    split at hz
    · rename_i hlt
      have hlt' : k.val < rs.val.length := by simpa using hlt
      obtain ⟨l0, h0, hz⟩ := (bind_eq_ok _ _ _).mp hz
      obtain ⟨_, rfl⟩ := vidx_ok _ _ _ h0
      obtain ⟨l1, h1, hz⟩ := (bind_eq_ok _ _ _).mp hz
      obtain ⟨hj, rfl⟩ := vidx_ok _ _ _ h1
      obtain ⟨b, hb, hz⟩ := (bind_eq_ok _ _ _).mp hz
      obtain ⟨d1, hd1, hz⟩ := (bind_eq_ok _ _ _).mp hz
      obtain ⟨k1, hk1, hz⟩ := (bind_eq_ok _ _ _).mp hz
      have := Result.ok_injective hz
      simp only [ControlFlow.cont.injEq] at this
      subst this
      have e3 := add1_ok _ _ hk1
      refine ⟨fun hf => ?_, by simp only; omega⟩
      dsimp only at hf
      split at hd1
      · rename_i hbt
        rw [hbt, hl hj] at hb
        rw [← BeamcProofs.CertCheck.SegprodGcInline.loc_eq_reg_true hb]
        exact List.getElem_mem _
      · cases Result.ok_injective hd1
        exact hI hf
    · simp at hz

/-- **`stub_gc_roots`' merge loop keeps a register of `more` that is no stub register**: a register
is skipped only for a stub register, and dropped only as a duplicate of one already listed. -/
theorem stub_gc_roots_loop0_reg {v : alloc.vec.Vec Std.U32} {rs more y : alloc.vec.Vec opt_verify.seg.Loc}
    {r : Std.U32}
    (hv : r ∉ v.val)
    (hm : opt_verify.seg.Loc.Reg r ∈ more.val)
    (h : mach_verify.segprod.stub_gc_roots_loop0 v rs more 0#usize = ok y) :
    opt_verify.seg.Loc.Reg r ∈ y.val := by
  unfold mach_verify.segprod.stub_gc_roots_loop0 at h
  obtain ⟨k0, hk0, hk0e⟩ := List.getElem_of_mem hm
  refine loop_ind _ (fun x => more.val.length - x.2.val)
    (fun x => ∀ k (hk : k < more.val.length), k < x.2.val →
      more.val[k] = .Reg r → opt_verify.seg.Loc.Reg r ∈ x.1.val)
    (fun y => opt_verify.seg.Loc.Reg r ∈ y.val) ?_ _ _
    (fun k _ hk => absurd hk (by simp)) h
  rintro ⟨rs1, j⟩ hI
  dsimp only at hI ⊢
  unfold mach_verify.segprod.stub_gc_roots_loop0.body
  simp only [alloc.vec.Vec.len]
  constructor
  · intro y hy
    split at hy
    · obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
      obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
      split at hy
      · obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy; simp at hy
      · obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
        obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
        obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
        simp at hy
    · rename_i hn
      have := Result.ok_injective hy
      simp only [ControlFlow.done.injEq] at this
      subst this
      have : ¬ j.val < more.val.length := by simpa using hn
      exact hI k0 hk0 (by omega) hk0e
  · intro x' hx
    split at hx
    · rename_i hlt
      have hlt' : j.val < more.val.length := by simpa using hlt
      obtain ⟨l, hl, hx⟩ := (bind_eq_ok _ _ _).mp hx
      obtain ⟨_, rfl⟩ := vidx_ok _ _ _ hl
      obtain ⟨skip, hskip, hx⟩ := (bind_eq_ok _ _ _).mp hx
      have here : more.val[j.val] = .Reg r → skip = false := by
        intro e
        rw [e] at hskip
        dsimp only at hskip
        cases skip
        · rfl
        · exact absurd (by simpa [alloc.vec.Vec.deref] using has_u32_true hskip) hv
      split at hx
      · rename_i hsk
        obtain ⟨j1, h5, hx⟩ := (bind_eq_ok _ _ _).mp hx
        have := Result.ok_injective hx
        simp only [ControlFlow.cont.injEq] at this
        subst this
        have e4 := add1_ok _ _ h5
        refine ⟨fun k hk hkj e => ?_, by simp only; omega⟩
        dsimp only at hkj ⊢
        by_cases hkj' : k = j.val
        · subst hkj'
          have := here e
          rw [hsk] at this
          cases this
        · exact hI k hk (by omega) e
      · rename_i hsk
        obtain ⟨dup, hdup, hx⟩ := (bind_eq_ok _ _ _).mp hx
        obtain ⟨rs2, hrs2, hx⟩ := (bind_eq_ok _ _ _).mp hx
        obtain ⟨j1, h5, hx⟩ := (bind_eq_ok _ _ _).mp hx
        have := Result.ok_injective hx
        simp only [ControlFlow.cont.injEq] at this
        subst this
        have e4 := add1_ok _ _ h5
        have mono : ∀ l, l ∈ rs1.val → l ∈ rs2.val := by
          split at hrs2
          · cases Result.ok_injective hrs2; exact fun _ h => h
          · obtain ⟨l1, -, hrs2⟩ := (bind_eq_ok _ _ _).mp hrs2
            obtain ⟨l2, -, hrs2⟩ := (bind_eq_ok _ _ _).mp hrs2
            intro l hm
            rw [Ssa.push_ok _ _ _ hrs2]
            exact List.mem_append_left _ hm
        refine ⟨fun k hk hkj e => ?_, by simp only; omega⟩
        dsimp only at hkj ⊢
        by_cases hkj' : k = j.val
        · subst hkj'
          split at hrs2
          · rename_i hd
            cases Result.ok_injective hrs2
            rw [hd] at hdup
            exact stub_dup_reg (fun _ => e) hdup
          · obtain ⟨l1, hl1, hrs2⟩ := (bind_eq_ok _ _ _).mp hrs2
            obtain ⟨_, rfl⟩ := vidx_ok _ _ _ hl1
            obtain ⟨l2, hl2, hrs2⟩ := (bind_eq_ok _ _ _).mp hrs2
            rw [loc_clone] at hl2
            cases Result.ok_injective hl2
            rw [Ssa.push_ok _ _ _ hrs2]
            exact List.mem_append_right _ (List.mem_singleton.mpr e.symm)
        · exact mono _ (hI k hk (by omega) e)
    · simp at hx

/-- **An unframed stub's row roots are `[Reg NONE]`** (`collects_where_framed` false). -/
theorem stub_row_roots_unframed {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena} {safepoint : Std.U32} {sp : Std.I64}
    {slots : alloc.vec.Vec Std.I32} {roots : alloc.vec.Vec opt_verify.seg.Loc}
    (h : mach_verify.segprod.stub_row_roots mf ar safepoint sp slots = ok (roots, ar'))
    (hf : ¬ BeamcProofs.CertCheck.SegprodGcInline.Framed mf safepoint sp) :
    opt_verify.seg.Loc.Reg opt_verify.seg.NONE ∈ roots.val := by
  unfold mach_verify.segprod.stub_row_roots at h
  obtain ⟨b, hb, h⟩ := (bind_eq_ok _ _ _).mp h
  rw [BeamcProofs.CertCheck.SegprodGcInline.cwf_false hf] at hb
  cases Result.ok_injective hb
  simp only [Bool.false_eq_true, ↓reduceIte] at h
  obtain ⟨rs, hrs, h⟩ := (bind_eq_ok _ _ _).mp h
  have e := Result.ok_injective h
  simp only [Prod.mk.injEq] at e
  obtain ⟨rfl, rfl⟩ := e
  rw [Ssa.push_ok _ _ _ hrs]
  simp

/-- `stub_gc_roots`' merge loop (the safepoint's roots after the stub's registers, without the
registers already listed and without duplicates): every root it adds is one of `more`, and it drops
none of `rs`. -/
theorem stub_gc_roots_loop0_spec {v : alloc.vec.Vec Std.U32} {rs more y : alloc.vec.Vec opt_verify.seg.Loc}
    (h : mach_verify.segprod.stub_gc_roots_loop0 v rs more 0#usize = ok y) :
    (∀ l ∈ y.val, l ∈ rs.val ∨ l ∈ more.val) ∧ ∀ l ∈ rs.val, l ∈ y.val := by
  unfold mach_verify.segprod.stub_gc_roots_loop0 at h
  refine loop_ind _ (fun x => more.val.length - x.2.val)
    (fun x => (∀ l ∈ x.1.val, l ∈ rs.val ∨ l ∈ more.val) ∧ ∀ l ∈ rs.val, l ∈ x.1.val)
    (fun y => (∀ l ∈ y.val, l ∈ rs.val ∨ l ∈ more.val) ∧ ∀ l ∈ rs.val, l ∈ y.val) ?_ _ _
    ⟨fun l hl => .inl hl, fun l hl => hl⟩ h
  rintro ⟨rs1, j⟩ ⟨hr, hk⟩
  dsimp only at hr hk ⊢
  unfold mach_verify.segprod.stub_gc_roots_loop0.body
  simp only [alloc.vec.Vec.len]
  constructor
  · intro y hy
    split at hy
    · obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
      obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
      split at hy
      · obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy; simp at hy
      · obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
        obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
        obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
        simp at hy
    · have := Result.ok_injective hy
      simp only [ControlFlow.done.injEq] at this
      subst this
      exact ⟨hr, hk⟩
  · intro x' hx
    split at hx
    · rename_i hlt
      have hlt' : j.val < more.val.length := by simpa using hlt
      obtain ⟨l, hl, hx⟩ := (bind_eq_ok _ _ _).mp hx
      obtain ⟨_, rfl⟩ := vidx_ok _ _ _ hl
      obtain ⟨skip, hskip, hx⟩ := (bind_eq_ok _ _ _).mp hx
      split at hx
      · obtain ⟨j1, h5, hx⟩ := (bind_eq_ok _ _ _).mp hx
        have := Result.ok_injective hx
        simp only [ControlFlow.cont.injEq] at this
        subst this
        have e4 := add1_ok _ _ h5
        exact ⟨⟨hr, hk⟩, by simp only; omega⟩
      · rename_i hsk
        obtain ⟨dup, -, hx⟩ := (bind_eq_ok _ _ _).mp hx
        obtain ⟨rs2, hrs2, hx⟩ := (bind_eq_ok _ _ _).mp hx
        obtain ⟨j1, h5, hx⟩ := (bind_eq_ok _ _ _).mp hx
        have := Result.ok_injective hx
        simp only [ControlFlow.cont.injEq] at this
        subst this
        have e4 := add1_ok _ _ h5
        refine ⟨⟨?_, ?_⟩, by simp only; omega⟩
        · split at hrs2
          · cases Result.ok_injective hrs2; exact hr
          · obtain ⟨l1, hl1, hrs2⟩ := (bind_eq_ok _ _ _).mp hrs2
            obtain ⟨_, rfl⟩ := vidx_ok _ _ _ hl1
            obtain ⟨l2, hl2, hrs2⟩ := (bind_eq_ok _ _ _).mp hrs2
            rw [loc_clone] at hl2
            cases Result.ok_injective hl2
            intro l hm
            rw [Ssa.push_ok _ _ _ hrs2] at hm
            rcases List.mem_append.mp hm with hm | hm
            · exact hr l hm
            · rw [List.mem_singleton.mp hm]
              exact .inr (List.getElem_mem _)
        · split at hrs2
          · cases Result.ok_injective hrs2; exact hk
          · obtain ⟨l1, -, hrs2⟩ := (bind_eq_ok _ _ _).mp hrs2
            obtain ⟨l2, -, hrs2⟩ := (bind_eq_ok _ _ _).mp hrs2
            intro l hm
            rw [Ssa.push_ok _ _ _ hrs2]
            exact List.mem_append_left _ (hk l hm)
    · simp at hx

/-! ## The stub arm pushes one `Gc` step (the walk's index is `prev'`) -/

/-- `p'` extends `p`'s step list: every step of `p'` is one of `p` with the same kind, or a new
one (past `p`'s length) that is not a `Gc`. -/
def NewNonGc (p p' : mach_verify.segprod.Prod) : Prop :=
  p.steps.val.length ≤ p'.steps.val.length ∧
  ∀ b (st' : opt_verify.seg.SymStep), p'.steps.val[b]? = some st' →
    (∃ st, p.steps.val[b]? = some st ∧ st.kind = st'.kind) ∨
    (p.steps.val.length ≤ b ∧ ¬ IsGc st'.kind)

theorem NewNonGc.refl (p : mach_verify.segprod.Prod) : NewNonGc p p :=
  ⟨le_refl _, fun _ st' hb => .inl ⟨st', hb, rfl⟩⟩

theorem NewNonGc.trans {p1 p2 p3 : mach_verify.segprod.Prod} (h1 : NewNonGc p1 p2)
    (h2 : NewNonGc p2 p3) : NewNonGc p1 p3 := by
  refine ⟨h1.1.trans h2.1, fun b st' hb => ?_⟩
  rcases h2.2 b st' hb with ⟨st, hst, hk⟩ | ⟨hl, hng⟩
  · rcases h1.2 b st hst with ⟨st0, h0, hk0⟩ | ⟨hl0, hng0⟩
    · exact .inl ⟨st0, h0, hk0.trans hk⟩
    · exact .inr ⟨hl0, by rw [← hk]; exact hng0⟩
  · exact .inr ⟨le_trans h1.1 hl, hng⟩

theorem link_nng {p : mach_verify.segprod.Prod} {first prev i p1 first1}
    (h : mach_verify.segprod.link p first prev i = ok (p1, first1)) : NewNonGc p p1 := by
  unfold mach_verify.segprod.link at h
  obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
  split at h
  · obtain ⟨i1, _, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨⟨ss, back⟩, hm, h⟩ := (bind_eq_ok _ _ _).mp h
    cases Result.ok_injective h
    obtain ⟨hi, hset⟩ := vec_index_mut_ok hm
    obtain ⟨hi', hss⟩ := vec_index_mut_val hm
    have hss' : ss = p.steps.val[i1.val]'hi' := hss
    have hset' := hset { ss with next := i }
    simp only at hset'
    refine ⟨?_, fun b st' hb => .inl ?_⟩
    · show p.steps.val.length ≤ (back { ss with next := i }).val.length
      rw [hset', List.length_set]
    · change (back { ss with next := i }).val[b]? = some st' at hb
      rw [hset'] at hb
      by_cases e : b = i1.val
      · subst e
        have hself : (p.steps.val.set i1.val { ss with next := i })[i1.val]? =
            some { ss with next := i } := by simp [hi]
        rw [hself] at hb
        cases Option.some.inj hb
        exact ⟨ss, by rw [hss', List.getElem?_eq_getElem hi'], rfl⟩
      · rw [List.getElem?_set_ne (Ne.symm e)] at hb
        exact ⟨st', hb, rfl⟩
  · cases Result.ok_injective h
    exact NewNonGc.refl _

theorem push_step_nng {p : mach_verify.segprod.Prod} {kind ws r p1}
    (h : mach_verify.segprod.push_step p kind ws = ok (r, p1)) (hk : ¬ IsGc kind) :
    NewNonGc p p1 := by
  unfold mach_verify.segprod.push_step at h
  try simp only [] at h
  split at h
  · cases Result.ok_injective h; exact NewNonGc.refl _
  · obtain ⟨v, hv, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
    cases Result.ok_injective h
    have vv := vec_push_val hv
    refine ⟨?_, fun b st' hb => ?_⟩
    · show p.steps.val.length ≤ v.val.length
      rw [vv]; simp
    · change v.val[b]? = some st' at hb
      rw [vv] at hb
      by_cases hlt : b < p.steps.val.length
      · left
        rw [List.getElem?_append_left hlt] at hb
        exact ⟨st', hb, rfl⟩
      · right
        refine ⟨by omega, ?_⟩
        rw [List.getElem?_append_right (by omega)] at hb
        have h0 : b - p.steps.val.length = 0 := by
          have := (List.getElem?_eq_some_iff.mp hb).1
          simp at this
          omega
        rw [h0] at hb
        simp at hb
        rw [← hb]
        exact hk

theorem end_not_gc : ¬ IsGc opt_verify.seg.StepKind.End := by
  rintro ⟨_, _, _, _, h⟩
  cases h

theorem float_not_gc : ¬ IsGc opt_verify.seg.StepKind.Float := by
  rintro ⟨_, _, _, _, h⟩
  cases h

theorem push_end_nng {p : mach_verify.segprod.Prod} {e : opt_verify.seg.SegEnd} {r p1}
    (h : mach_verify.segprod.push_end p e = ok (r, p1)) : NewNonGc p p1 := by
  unfold mach_verify.segprod.push_end at h
  obtain ⟨⟨r0, p0⟩, hps, h⟩ := (bind_eq_ok _ _ _).mp h
  have A := push_step_nng hps end_not_gc
  obtain ⟨cf, hcf, h⟩ := (bind_eq_ok _ _ _).mp h
  rcases branch_cases hcf with ⟨v, rfl, rfl⟩ | ⟨c, rfl, rfl⟩
  · obtain ⟨w, -, h⟩ := (bind_eq_ok _ _ _).mp h
    cases Result.ok_injective h
    exact A
  · obtain ⟨r1, -, h⟩ := (bind_eq_ok _ _ _).mp h
    cases Result.ok_injective h
    exact A

theorem push_edge_nng {p : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {block : Std.U32} {s : Std.I64} {r p1}
    (h : mach_verify.segprod.push_edge p mf block s = ok (r, p1)) : NewNonGc p p1 := by
  unfold mach_verify.segprod.push_edge at h
  obtain ⟨o, -, h⟩ := (bind_eq_ok _ _ _).mp h
  split at h
  · cases Result.ok_injective h; exact NewNonGc.refl _
  · exact push_end_nng h

theorem push_rt_clobbers_nng {p : mach_verify.segprod.Prod} {first prev keep p1 first1 prev1}
    (h : mach_verify.segprod.push_rt_clobbers p first prev keep = ok (.Ok (), p1, first1, prev1)) :
    NewNonGc p p1 := by
  unfold mach_verify.segprod.push_rt_clobbers at h
  obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨ws1, _, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨⟨r, p0⟩, hps, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨cf, hcf, h⟩ := (bind_eq_ok _ _ _).mp h
  rcases branch_cases hcf with ⟨v, rfl, rfl⟩ | ⟨c, rfl, rfl⟩
  · dsimp only at h
    obtain ⟨⟨p2, f2⟩, hl, h⟩ := (bind_eq_ok _ _ _).mp h
    cases Result.ok_injective h
    exact (push_step_nng hps float_not_gc).trans (link_nng hl)
  · dsimp only at h
    obtain ⟨r1, hr, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨c', rfl⟩ := residual_err hr
    simp at h

/-- **One `Gc` step**: steps `p → p1` that add no `Gc`, one `push_step` (at `g`), then steps that
add no `Gc`: the only new `Gc` step is at `g`. -/
theorem gc_unique {p p1 p2 p3 : mach_verify.segprod.Prod} {k ws} {g : Std.U32}
    (h1 : NewNonGc p p1) (h2 : mach_verify.segprod.push_step p1 k ws = ok (.Ok g, p2))
    (h3 : NewNonGc p2 p3) :
    ∀ j (b : opt_verify.seg.SymStep), p.steps.val.length ≤ j → p3.steps.val[j]? = some b →
      IsGc b.kind → j = g.val := by
  intro j b hj hb hg
  obtain ⟨hv, hgv, -, -⟩ := push_step_ok h2
  rcases h3.2 j b hb with ⟨st2, h2b, hk⟩ | ⟨-, hng⟩
  · rw [hv] at h2b
    by_cases hlt : j < p1.steps.val.length
    · rw [List.getElem?_append_left hlt] at h2b
      rcases h1.2 j st2 h2b with ⟨st, hst, -⟩ | ⟨-, hng⟩
      · have := (List.getElem?_eq_some_iff.mp hst).1
        omega
      · exact absurd (by rw [hk]; exact hg) hng
    · have := (List.getElem?_eq_some_iff.mp h2b).1
      simp at this
      omega
  · exact absurd hg hng

set_option maxHeartbeats 1000000 in
/-- The stub arm of `jcc` from `push_rt_clobbers` on (`RtStub.stub_tail` with the `Gc` step's
fields kept): the `Gc` step is `Gc stub.sp roots kept room`, `room` from `heap_room` on `p`. -/
theorem stub_tail_gc {p : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {pos : Std.Usize} {stub : mach_verify.segprod.Stub} {first prev : Std.U32}
    {s1 : Slice Std.U32} {roots kept : alloc.vec.Vec opt_verify.seg.Loc}
    {ar1 : BeamcCore.Opt.ssa_sym.sym.Arena} {s : Std.I64}
    {sub : alloc.vec.Vec mach_verify.segprod.Task} {o p' ar' first' prev' sub'}
    (h : (do
            let (r, p1, first1, prev1) ←
              mach_verify.segprod.push_rt_clobbers p first prev s1
            let cf ← core.result.Result.Insts.CoreOpsTry.branch r
            match cf with
            | core.ops.control_flow.ControlFlow.Continue _ =>
              let room ← mach_verify.segprod.heap_room p1 mf pos stub
              let (r1, p2) ←
                mach_verify.segprod.push_step p1 (opt_verify.seg.StepKind.Gc
                  stub.sp roots kept room)
                  (alloc.vec.Vec.new opt_verify.seg.Write)
              let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
              match cf1 with
              | core.ops.control_flow.ControlFlow.Continue val =>
                let (p3, first2) ←
                  mach_verify.segprod.link p2 first1 prev1 val
                let c ← mach_verify.segprod.cut_of p3 stub.back
                if c != opt_verify.seg.NONE
                then
                  let (r2, p4) ← mach_verify.segprod.push_edge p3 mf c s
                  let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
                  match cf2 with
                  | core.ops.control_flow.ControlFlow.Continue val1 =>
                    let (p5, first3) ←
                      mach_verify.segprod.link p4 first2 val val1
                    ok (core.result.Result.Ok mach_verify.segprod.Op.Done, p5,
                      ar1, first3, val, sub)
                  | core.ops.control_flow.ControlFlow.Break residual =>
                    let r3 ←
                      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                        mach_verify.segprod.Op (core.convert.FromSame Std.U16)
                        residual
                    ok (r3, p4, ar1, first2, val, sub)
                else
                  let «at» ← mach_verify.segprod.label_at p3 stub.back
                  if «at» = mach_verify.segprod.NOPOS
                  then
                    ok (core.result.Result.Err
                      mach_verify.segprod.ERR_MISSING_LABEL, p3, ar1, first2,
                      val, sub)
                  else
                    ok (core.result.Result.Ok (mach_verify.segprod.Op.Goto
                      «at»), p3, ar1, first2, val, sub)
              | core.ops.control_flow.ControlFlow.Break residual =>
                let r2 ←
                  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                    mach_verify.segprod.Op (core.convert.FromSame Std.U16)
                    residual
                ok (r2, p2, ar1, first1, prev1, sub)
            | core.ops.control_flow.ControlFlow.Break residual =>
              let r1 ←
                core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                  mach_verify.segprod.Op (core.convert.FromSame Std.U16)
                  residual
              ok (r1, p1, ar1, first1, prev1, sub)) =
        ok (.Ok o, p', ar', first', prev', sub')) :
    StubGc p p' mf pos stub roots kept prev' ∧ ar' = ar1 := by
  obtain ⟨⟨r, p1, f1, q1⟩, hpr, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨cf, hcf, h⟩ := (bind_eq_ok _ _ _).mp h
  rcases branch_cases hcf with ⟨v, rfl, rfl⟩ | ⟨c, rfl, rfl⟩
  · cases v
    dsimp only at h
    obtain ⟨room, hroom, h⟩ := (bind_eq_ok _ _ _).mp h
    have hroomp : mach_verify.segprod.heap_room p mf pos stub = ok room := by
      rw [← heap_room_ri (push_rt_clobbers_ext hpr).rest.ri]; exact hroom
    obtain ⟨⟨r1, p2⟩, hps, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨cf1, hcf1, h⟩ := (bind_eq_ok _ _ _).mp h
    rcases branch_cases hcf1 with ⟨g, rfl, rfl⟩ | ⟨c1, rfl, rfl⟩
    · dsimp only at h
      obtain ⟨⟨p3, f3⟩, hl, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨⟨st, h1, h2, h3⟩, sg, h4, h5⟩ := float_gc_pair hpr hps hl
      obtain ⟨hq, -, st0, hst0, -⟩ := push_rt_clobbers_ok hpr
      obtain ⟨-, hg, -, -⟩ := push_step_ok hps
      have hqg : q1.val ≠ g.val := by
        have := (List.getElem?_eq_some_iff.mp hst0).1
        omega
      obtain ⟨c, -, h⟩ := (bind_eq_ok _ _ _).mp h
      split at h
      · obtain ⟨⟨r2, p4⟩, hpe, h⟩ := (bind_eq_ok _ _ _).mp h
        obtain ⟨cf2, hcf2, h⟩ := (bind_eq_ok _ _ _).mp h
        rcases branch_cases hcf2 with ⟨e, rfl, rfl⟩ | ⟨c2, rfl, rfl⟩
        · dsimp only at h
          obtain ⟨⟨p5, f5⟩, hl2, h⟩ := (bind_eq_ok _ _ _).mp h
          have e := Result.ok_injective h
          simp only [Prod.mk.injEq] at e
          obtain ⟨-, rfl, rfl, -, rfl, -⟩ := e
          have pre := push_end_prefix (push_edge_ok_end hpe)
          refine ⟨⟨q1, hq, ⟨st, ?_, h2, h3⟩, ?_⟩, rfl⟩
          · rw [link_ne hl2 _ hqg]; exact pre _ _ h1
          · obtain ⟨sg', hsg', hk'⟩ := link_kind hl2 _ _ (pre _ _ h4)
            exact ⟨sg', hsg', room, hroomp, by rw [hk', h5],
              gc_unique (push_rt_clobbers_nng hpr) hps
                ((link_nng hl).trans ((push_edge_nng hpe).trans (link_nng hl2)))⟩
        · dsimp only at h
          obtain ⟨r3, hr, h⟩ := (bind_eq_ok _ _ _).mp h
          obtain ⟨c', rfl⟩ := residual_err hr
          simp at h
      · obtain ⟨a, -, h⟩ := (bind_eq_ok _ _ _).mp h
        split at h
        · simp at h
        · have e := Result.ok_injective h
          simp only [Prod.mk.injEq] at e
          obtain ⟨-, rfl, rfl, -, rfl, -⟩ := e
          exact ⟨⟨q1, hq, ⟨st, h1, h2, h3⟩, sg, h4, room, hroomp, h5,
            gc_unique (push_rt_clobbers_nng hpr) hps (link_nng hl)⟩, rfl⟩
    · dsimp only at h
      obtain ⟨r2, hr, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨c', rfl⟩ := residual_err hr
      simp at h
  · dsimp only at h
    obtain ⟨r1, hr, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨c', rfl⟩ := residual_err hr
    simp at h

/-- `row_has_slot mf sp off = ok true`: the safepoint row `sp` has a stack-slot root at `off`. -/
def RowSlot (mf : BeamcCore.Mach.mach.PhysMachFunction) (sp : Std.U32) (off : Std.I32) : Prop :=
  ∃ row, mf.safepoints.val[sp.val]? = some row ∧ ∃ e ∈ row.roots.val,
    e.loc_kind = .StackSlot ∧ (IScalar.cast .I64 e.reg_or_slot) = IScalar.cast .I64 off

theorem row_has_slot_true {mf : BeamcCore.Mach.mach.PhysMachFunction} {sp : Std.U32} {off : Std.I32}
    (h : mach_verify.segprod.row_has_slot mf sp off = ok true) : RowSlot mf sp off := by
  unfold mach_verify.segprod.row_has_slot at h
  obtain ⟨i, hi, h⟩ := (bind_eq_ok _ _ _).mp h
  have hiv : i.val = sp.val := by
    have := (Result.ok_injective hi).symm
    rw [this]; exact cast_usize_u32 sp
  simp only [alloc.vec.Vec.len] at h
  split at h
  · obtain ⟨i2, hi2, h⟩ := (bind_eq_ok _ _ _).mp h
    have hi2v : i2.val = sp.val := by
      have := (Result.ok_injective hi2).symm
      rw [this]; exact cast_usize_u32 sp
    obtain ⟨ms, hms, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨hl, rfl⟩ := vidx_ok _ _ _ hms
    refine ⟨_, by rw [← hi2v]; exact List.getElem?_eq_getElem hl, ?_⟩
    unfold mach_verify.segprod.row_has_slot_loop at h
    generalize (mf.safepoints.val[i2.val]).roots = rs at h ⊢
    refine loop_ind _ (fun z => rs.val.length - z.2.val)
      (fun z => z.1 = true → ∃ e ∈ rs.val, e.loc_kind = .StackSlot ∧
        (IScalar.cast .I64 e.reg_or_slot) = IScalar.cast .I64 off)
      (fun z => z = true → ∃ e ∈ rs.val, e.loc_kind = .StackSlot ∧
        (IScalar.cast .I64 e.reg_or_slot) = IScalar.cast .I64 off) ?_ _ _
      (fun e => by simp at e) h rfl
    rintro ⟨hit, k⟩ hI
    dsimp only at hI ⊢
    unfold mach_verify.segprod.row_has_slot_loop.body
    simp only [alloc.vec.Vec.len]
    constructor
    · intro y hy
      split at hy
      · obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
        obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
        obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
        simp at hy
      · have := Result.ok_injective hy
        simp only [ControlFlow.done.injEq] at this
        subst this
        exact hI
    · intro z' hz
      split at hz
      · rename_i hlt
        have hlt' : k.val < rs.val.length := by simpa using hlt
        obtain ⟨smr, hsmr, hz⟩ := (bind_eq_ok _ _ _).mp hz
        obtain ⟨_, rfl⟩ := vidx_ok _ _ _ hsmr
        obtain ⟨h1, hh1, hz⟩ := (bind_eq_ok _ _ _).mp hz
        obtain ⟨k1, hk1, hz⟩ := (bind_eq_ok _ _ _).mp hz
        have := Result.ok_injective hz
        simp only [ControlFlow.cont.injEq] at this
        subst this
        have e1 := add1_ok _ _ hk1
        refine ⟨fun ht => ?_, by simp only; omega⟩
        dsimp only at ht
        split at hh1
        · cases Result.ok_injective hh1; exact hI ht
        · rename_i hkind
          obtain ⟨i2', hi2', hh1⟩ := (bind_eq_ok _ _ _).mp hh1
          obtain ⟨i3', hi3', hh1⟩ := (bind_eq_ok _ _ _).mp hh1
          split at hh1
          · rename_i heq
            refine ⟨_, List.getElem_mem hlt', hkind, ?_⟩
            have e2 : i2' = IScalar.cast .I64 (rs.val[k.val]).reg_or_slot := by
              simpa [lift] using hi2'.symm
            have e3 : i3' = IScalar.cast .I64 off := by simpa [lift] using hi3'.symm
            rw [← e2, ← e3]; exact heq
          · cases Result.ok_injective hh1; exact hI ht
        · cases Result.ok_injective hh1; exact hI ht
      · simp at hz
  · simp at h

/-- What `stub_reg_split` gives (`rr` the root registers, `kept` the rest): at a stack growth
(`NONE`) nothing; at a safepoint every saved register is in one of the two lists, a root register
is a saved register whose save slot the row has (`RowSlot`), a kept one a saved register. -/
def RegSplit (mf : BeamcCore.Mach.mach.PhysMachFunction) (stub : mach_verify.segprod.Stub)
    (rr kept : alloc.vec.Vec opt_verify.seg.Loc) : Prop :=
  (stub.sp = opt_verify.seg.NONE → rr.val = [] ∧ kept.val = []) ∧
  (∀ l ∈ rr.val, ∃ (i : Nat) (hi : i < stub.regs.val.length) (hs : i < stub.slots.val.length),
    l = .Reg stub.regs.val[i] ∧ RowSlot mf stub.sp stub.slots.val[i]) ∧
  (∀ l ∈ kept.val, ∃ (i : Nat) (hi : i < stub.regs.val.length), l = .Reg stub.regs.val[i]) ∧
  (stub.sp ≠ opt_verify.seg.NONE → ∀ (i : Nat) (hi : i < stub.regs.val.length),
    opt_verify.seg.Loc.Reg stub.regs.val[i] ∈ rr.val ∨ opt_verify.seg.Loc.Reg stub.regs.val[i] ∈ kept.val)

set_option maxHeartbeats 1000000 in
theorem stub_reg_split_spec {mf : BeamcCore.Mach.mach.PhysMachFunction} {stub : mach_verify.segprod.Stub}
    {rr kept : alloc.vec.Vec opt_verify.seg.Loc}
    (h : mach_verify.segprod.stub_reg_split mf stub = ok (rr, kept)) : RegSplit mf stub rr kept := by
  unfold mach_verify.segprod.stub_reg_split at h
  split at h
  · rename_i hn
    have hn' : stub.sp ≠ opt_verify.seg.NONE := by simpa [bne_iff_ne] using hn
    unfold mach_verify.segprod.stub_reg_split_loop at h
    refine loop_ind _ (fun z => stub.regs.val.length - z.2.2.val)
      (fun z => z.2.2.val ≤ stub.regs.val.length ∧
        (∀ l ∈ z.1.val, ∃ (i : Nat) (hi : i < stub.regs.val.length) (hs : i < stub.slots.val.length),
          l = .Reg stub.regs.val[i] ∧ RowSlot mf stub.sp stub.slots.val[i]) ∧
        (∀ l ∈ z.2.1.val, ∃ (i : Nat) (hi : i < stub.regs.val.length), l = .Reg stub.regs.val[i]) ∧
        (∀ (i : Nat) (hi : i < stub.regs.val.length), i < z.2.2.val →
          opt_verify.seg.Loc.Reg stub.regs.val[i] ∈ z.1.val ∨
            opt_verify.seg.Loc.Reg stub.regs.val[i] ∈ z.2.1.val))
      (fun y => RegSplit mf stub y.1 y.2) ?_ _ _
      ⟨by simp, by simp, by simp, fun i hi h0 => absurd h0 (by simp)⟩ h
    rintro ⟨r0, k0, i⟩ ⟨hle, hR, hK, hA⟩
    dsimp only at hle hR hK hA ⊢
    unfold mach_verify.segprod.stub_reg_split_loop.body
    simp only [alloc.vec.Vec.len]
    constructor
    · intro y hy
      split at hy
      · obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
        obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
        simp at hy
      · rename_i hge
        have := Result.ok_injective hy
        simp only [ControlFlow.done.injEq] at this
        subst this
        have hi : i.val = stub.regs.val.length := by
          have : ¬ i.val < stub.regs.val.length := by simpa using hge
          omega
        exact ⟨fun e => (hn' e).elim, hR, hK, fun _ j hj => hA j hj (by omega)⟩
    · intro z' hz
      split at hz
      · rename_i hlt
        have hlt' : i.val < stub.regs.val.length := by simpa using hlt
        obtain ⟨⟨r1, k1⟩, hrk, hz⟩ := (bind_eq_ok _ _ _).mp hz
        obtain ⟨i4, hi4, hz⟩ := (bind_eq_ok _ _ _).mp hz
        have := Result.ok_injective hz
        simp only [ControlFlow.cont.injEq] at this
        subst this
        have e4 := add1_ok _ _ hi4
        refine ⟨⟨by simp only; omega, ?_⟩, by simp only; omega⟩
        dsimp only
        split at hrk
        · rename_i hls
          have hls' : i.val < stub.slots.val.length := by simpa using hls
          obtain ⟨o, ho, hrk⟩ := (bind_eq_ok _ _ _).mp hrk
          obtain ⟨_, rfl⟩ := vidx_ok _ _ _ ho
          obtain ⟨b, hb, hrk⟩ := (bind_eq_ok _ _ _).mp hrk
          split at hrk
          · rename_i hbt
            obtain ⟨i5, hi5, hrk⟩ := (bind_eq_ok _ _ _).mp hrk
            obtain ⟨_, rfl⟩ := vidx_ok _ _ _ hi5
            obtain ⟨r2, hr2, hrk⟩ := (bind_eq_ok _ _ _).mp hrk
            have e := Result.ok_injective hrk
            simp only [Prod.mk.injEq] at e
            obtain ⟨rfl, rfl⟩ := e
            have hrow : RowSlot mf stub.sp stub.slots.val[i.val] := by
              rw [hbt] at hb; exact row_has_slot_true hb
            refine ⟨fun l hl => ?_, hK, fun j hj hji => ?_⟩
            · rw [Ssa.push_ok _ _ _ hr2] at hl
              rcases List.mem_append.mp hl with hl | hl
              · exact hR l hl
              · rw [List.mem_singleton.mp hl]; exact ⟨i.val, hlt', hls', rfl, hrow⟩
            · by_cases hji' : j = i.val
              · subst hji'; left; rw [Ssa.push_ok _ _ _ hr2]; simp
              · rcases hA j hj (by omega) with h1 | h1
                · left; rw [Ssa.push_ok _ _ _ hr2]; exact List.mem_append_left _ h1
                · right; exact h1
          · obtain ⟨i5, hi5, hrk⟩ := (bind_eq_ok _ _ _).mp hrk
            obtain ⟨_, rfl⟩ := vidx_ok _ _ _ hi5
            obtain ⟨k2, hk2, hrk⟩ := (bind_eq_ok _ _ _).mp hrk
            have e := Result.ok_injective hrk
            simp only [Prod.mk.injEq] at e
            obtain ⟨rfl, rfl⟩ := e
            refine ⟨hR, fun l hl => ?_, fun j hj hji => ?_⟩
            · rw [Ssa.push_ok _ _ _ hk2] at hl
              rcases List.mem_append.mp hl with hl | hl
              · exact hK l hl
              · rw [List.mem_singleton.mp hl]; exact ⟨i.val, hlt', rfl⟩
            · by_cases hji' : j = i.val
              · subst hji'; right; rw [Ssa.push_ok _ _ _ hk2]; simp
              · rcases hA j hj (by omega) with h1 | h1
                · left; exact h1
                · right; rw [Ssa.push_ok _ _ _ hk2]; exact List.mem_append_left _ h1
        · obtain ⟨i5, hi5, hrk⟩ := (bind_eq_ok _ _ _).mp hrk
          obtain ⟨_, rfl⟩ := vidx_ok _ _ _ hi5
          obtain ⟨k2, hk2, hrk⟩ := (bind_eq_ok _ _ _).mp hrk
          have e := Result.ok_injective hrk
          simp only [Prod.mk.injEq] at e
          obtain ⟨rfl, rfl⟩ := e
          refine ⟨hR, fun l hl => ?_, fun j hj hji => ?_⟩
          · rw [Ssa.push_ok _ _ _ hk2] at hl
            rcases List.mem_append.mp hl with hl | hl
            · exact hK l hl
            · rw [List.mem_singleton.mp hl]; exact ⟨i.val, hlt', rfl⟩
          · by_cases hji' : j = i.val
            · subst hji'; right; rw [Ssa.push_ok _ _ _ hk2]; simp
            · rcases hA j hj (by omega) with h1 | h1
              · left; exact h1
              · right; rw [Ssa.push_ok _ _ _ hk2]; exact List.mem_append_left _ h1
      · simp at hz
  · rename_i hn
    have hn' : stub.sp = opt_verify.seg.NONE := UScalar.eq_of_val_eq (by simpa [bne_iff_ne] using hn)
    have e := Result.ok_injective h
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    exact ⟨fun _ => ⟨rfl, rfl⟩, by simp, by simp, fun e => (e hn').elim⟩

/-- **`row_has_slot` says `false` only when the row has no stack-slot root at `off`**
(the converse of `row_has_slot_true`): a `kept` register's slot is no `RowSlot`. -/
theorem row_has_slot_false {mf : BeamcCore.Mach.mach.PhysMachFunction} {sp : Std.U32} {off : Std.I32}
    (h : mach_verify.segprod.row_has_slot mf sp off = ok false) : ¬ RowSlot mf sp off := by
  rintro ⟨row, hrow, e, he, hk, hc⟩
  unfold mach_verify.segprod.row_has_slot at h
  obtain ⟨i, hi, h⟩ := (bind_eq_ok _ _ _).mp h
  have hiv : i.val = sp.val := by
    have := (Result.ok_injective hi).symm
    rw [this]; exact BeamcProofs.CertCheck.SegprodGcInline.cast_usize_u32 sp
  simp only [alloc.vec.Vec.len] at h
  split at h
  · obtain ⟨i2, hi2, h⟩ := (bind_eq_ok _ _ _).mp h
    have hi2v : i2.val = sp.val := by
      have := (Result.ok_injective hi2).symm
      rw [this]; exact BeamcProofs.CertCheck.SegprodGcInline.cast_usize_u32 sp
    obtain ⟨ms, hms, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨hl, rfl⟩ := vidx_ok _ _ _ hms
    have hrow' : mf.safepoints.val[i2.val] = row := by
      have := hrow; rw [← hi2v, List.getElem?_eq_getElem hl] at this; exact Option.some.inj this
    rw [hrow'] at h
    unfold mach_verify.segprod.row_has_slot_loop at h
    have key := loop_ind _ (fun z => row.roots.val.length - z.2.val)
      (fun z => z.1 = false → ∀ (j : Nat) (hj : j < row.roots.val.length), j < z.2.val →
        ¬ ((row.roots.val[j]).loc_kind = .StackSlot ∧
          IScalar.cast .I64 (row.roots.val[j]).reg_or_slot = IScalar.cast .I64 off))
      (fun z => z = false → ∀ (j : Nat) (hj : j < row.roots.val.length),
        ¬ ((row.roots.val[j]).loc_kind = .StackSlot ∧
          IScalar.cast .I64 (row.roots.val[j]).reg_or_slot = IScalar.cast .I64 off)) ?_ _ _
      (fun _ j _ h0 => absurd h0 (by simp)) h rfl
    · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem he
      exact key j hj ⟨hk, hc⟩
    rintro ⟨hit, k⟩ hI
    dsimp only at hI ⊢
    unfold mach_verify.segprod.row_has_slot_loop.body
    simp only [alloc.vec.Vec.len]
    constructor
    · intro y hy
      split at hy
      · obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
        obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
        obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
        simp at hy
      · rename_i hge
        have := Result.ok_injective hy
        simp only [ControlFlow.done.injEq] at this
        subst this
        intro hf j hj
        exact hI hf j hj (by simp at hge; omega)
    · intro z' hz
      split at hz
      · rename_i hlt
        have hlt' : k.val < row.roots.val.length := by simpa using hlt
        obtain ⟨smr, hsmr, hz⟩ := (bind_eq_ok _ _ _).mp hz
        obtain ⟨_, rfl⟩ := vidx_ok _ _ _ hsmr
        obtain ⟨h1, hh1, hz⟩ := (bind_eq_ok _ _ _).mp hz
        obtain ⟨k1, hk1, hz⟩ := (bind_eq_ok _ _ _).mp hz
        have := Result.ok_injective hz
        simp only [ControlFlow.cont.injEq] at this
        subst this
        have e1 := add1_ok _ _ hk1
        refine ⟨fun hf j hj hjk => ?_, by simp only; omega⟩
        dsimp only at hf hjk
        rcases Nat.lt_or_ge j k.val with hjk' | hjk'
        · split at hh1
          · cases Result.ok_injective hh1; exact hI hf j hj hjk'
          · obtain ⟨_, -, hh1⟩ := (bind_eq_ok _ _ _).mp hh1
            obtain ⟨_, -, hh1⟩ := (bind_eq_ok _ _ _).mp hh1
            split at hh1
            · cases Result.ok_injective hh1; cases hf
            · cases Result.ok_injective hh1; exact hI hf j hj hjk'
          · cases Result.ok_injective hh1; exact hI hf j hj hjk'
        · have hjk2 : j = k.val := by omega
          subst hjk2
          split at hh1
          · rename_i hkind; rintro ⟨h2, -⟩; rw [hkind] at h2; cases h2
          · obtain ⟨i2', hi2', hh1⟩ := (bind_eq_ok _ _ _).mp hh1
            obtain ⟨i3', hi3', hh1⟩ := (bind_eq_ok _ _ _).mp hh1
            split at hh1
            · cases Result.ok_injective hh1; cases hf
            · rename_i hne
              rintro ⟨-, h3⟩
              apply hne
              have e2 : i2' = IScalar.cast .I64 (row.roots.val[k.val]).reg_or_slot := by
                simpa [lift] using hi2'.symm
              have e3 : i3' = IScalar.cast .I64 off := by simpa [lift] using hi3'.symm
              rw [e2, e3]; exact h3
          · rename_i hkind; rintro ⟨h2, -⟩; rw [hkind] at h2; cases h2
      · simp at hz
  · rename_i hge
    have : sp.val < mf.safepoints.val.length := by
      by_contra hc'
      rw [List.getElem?_eq_none (by omega)] at hrow; cases hrow
    exact absurd (by simpa [hiv] using this) hge

/-- What `stub_reg_split` puts in `kept`: a stub register whose save slot (if any) the row does not
have as a stack-slot root (`row_has_slot = false`, `row_has_slot_false`). -/
def KeptNotRow (mf : BeamcCore.Mach.mach.PhysMachFunction) (stub : mach_verify.segprod.Stub)
    (kept : alloc.vec.Vec opt_verify.seg.Loc) : Prop :=
  ∀ l ∈ kept.val, ∃ (i : Nat) (hi : i < stub.regs.val.length), l = .Reg stub.regs.val[i] ∧
    ∀ hs : i < stub.slots.val.length, ¬ RowSlot mf stub.sp stub.slots.val[i]

set_option maxHeartbeats 1000000 in
theorem stub_reg_split_kept {mf : BeamcCore.Mach.mach.PhysMachFunction} {stub : mach_verify.segprod.Stub}
    {rr kept : alloc.vec.Vec opt_verify.seg.Loc}
    (h : mach_verify.segprod.stub_reg_split mf stub = ok (rr, kept)) : KeptNotRow mf stub kept := by
  unfold mach_verify.segprod.stub_reg_split at h
  split at h
  · unfold mach_verify.segprod.stub_reg_split_loop at h
    refine loop_ind _ (fun z => stub.regs.val.length - z.2.2.val)
      (fun z => KeptNotRow mf stub z.2.1) (fun y => KeptNotRow mf stub y.2) ?_ _ _
      (by intro l hl; simp at hl) h
    rintro ⟨r0, k0, i⟩ hK
    dsimp only at hK ⊢
    unfold mach_verify.segprod.stub_reg_split_loop.body
    simp only [alloc.vec.Vec.len]
    constructor
    · intro y hy
      split at hy
      · obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
        obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
        simp at hy
      · have := Result.ok_injective hy
        simp only [ControlFlow.done.injEq] at this
        subst this
        exact hK
    · intro z' hz
      split at hz
      · rename_i hlt
        have hlt' : i.val < stub.regs.val.length := by simpa using hlt
        obtain ⟨⟨r1, k1⟩, hrk, hz⟩ := (bind_eq_ok _ _ _).mp hz
        obtain ⟨i4, hi4, hz⟩ := (bind_eq_ok _ _ _).mp hz
        have := Result.ok_injective hz
        simp only [ControlFlow.cont.injEq] at this
        subst this
        have e4 := add1_ok _ _ hi4
        refine ⟨?_, by simp only; omega⟩
        dsimp only
        split at hrk
        · rename_i hls
          have hls' : i.val < stub.slots.val.length := by simpa using hls
          obtain ⟨o, ho, hrk⟩ := (bind_eq_ok _ _ _).mp hrk
          obtain ⟨_, rfl⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ ho
          obtain ⟨b, hb, hrk⟩ := (bind_eq_ok _ _ _).mp hrk
          split at hrk
          · obtain ⟨i5, hi5, hrk⟩ := (bind_eq_ok _ _ _).mp hrk
            obtain ⟨_, rfl⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hi5
            obtain ⟨r2, hr2, hrk⟩ := (bind_eq_ok _ _ _).mp hrk
            have e := Result.ok_injective hrk
            simp only [Prod.mk.injEq] at e
            obtain ⟨rfl, rfl⟩ := e
            exact hK
          · rename_i hbf
            have hb' : mach_verify.segprod.row_has_slot mf stub.sp stub.slots.val[i.val] = ok false := by
              cases b
              · exact hb
              · exact absurd rfl hbf
            obtain ⟨i5, hi5, hrk⟩ := (bind_eq_ok _ _ _).mp hrk
            obtain ⟨_, rfl⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hi5
            obtain ⟨k2, hk2, hrk⟩ := (bind_eq_ok _ _ _).mp hrk
            have e := Result.ok_injective hrk
            simp only [Prod.mk.injEq] at e
            obtain ⟨rfl, rfl⟩ := e
            intro l hl
            rw [BeamcProofs.Ssa.push_ok _ _ _ hk2] at hl
            rcases List.mem_append.mp hl with hl | hl
            · exact hK l hl
            · rw [List.mem_singleton.mp hl]
              exact ⟨i.val, hlt', rfl, fun _ => row_has_slot_false hb'⟩
        · rename_i hls
          obtain ⟨i5, hi5, hrk⟩ := (bind_eq_ok _ _ _).mp hrk
          obtain ⟨_, rfl⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hi5
          obtain ⟨k2, hk2, hrk⟩ := (bind_eq_ok _ _ _).mp hrk
          have e := Result.ok_injective hrk
          simp only [Prod.mk.injEq] at e
          obtain ⟨rfl, rfl⟩ := e
          intro l hl
          rw [BeamcProofs.Ssa.push_ok _ _ _ hk2] at hl
          rcases List.mem_append.mp hl with hl | hl
          · exact hK l hl
          · rw [List.mem_singleton.mp hl]
            refine ⟨i.val, hlt', rfl, fun hs => absurd hs ?_⟩
            simpa using hls
      · simp at hz
  · have e := Result.ok_injective h
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    intro l hl; simp at hl

theorem cast_i64_val' (x : Std.I32) : (IScalar.cast .I64 x).val = x.val := by
  rw [IScalar.cast_val_eq]
  have h1 := BitVec.two_mul_toInt_lt (x := I32.bv x)
  have h2 := BitVec.le_two_mul_toInt (x := I32.bv x)
  have hv : x.val = (I32.bv x).toInt := rfl
  simp only [IScalarTy.I64_numBits_eq, IScalarTy.I32_numBits_eq] at *
  rw [hv, show Min.min 64 32 = 32 from rfl]
  apply Int.bmod_eq_of_le <;> simp <;> omega

/-! ## `stub_row_roots`: the row's roots without the save slots (by offset) -/

open BeamcProofs.CertCheck.SegprodGcInline (RootOf root_step) in
/-- `has_off slots o = ok false`: no save slot is at offset `o`. -/
theorem has_off_false {slots : alloc.vec.Vec Std.I32} {o : Std.I64}
    (h : mach_verify.segprod.has_off slots o = ok false) : ∀ y ∈ slots.val, IScalar.cast .I64 y ≠ o := by
  unfold mach_verify.segprod.has_off mach_verify.segprod.has_off_loop at h
  refine loop_ind _ (fun z => slots.val.length - z.2.val)
    (fun z => z.2.val ≤ slots.val.length ∧ (z.1 = false → ∀ k (hk : k < z.2.val)
      (hk' : k < slots.val.length), IScalar.cast .I64 slots.val[k] ≠ o))
    (fun z => z = false → ∀ y ∈ slots.val, IScalar.cast .I64 y ≠ o) ?_ _ _
    ⟨by simp, fun _ k hk => absurd hk (by simp)⟩ h rfl
  rintro ⟨fd, i⟩ ⟨hi, hI⟩
  dsimp only at hi hI ⊢
  unfold mach_verify.segprod.has_off_loop.body
  simp only [alloc.vec.Vec.len]
  constructor
  · intro y hy
    try dsimp only at hy
    split at hy
    · obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
      obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
      obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
      obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
      simp at hy
    · rename_i hn
      have := Result.ok_injective hy
      simp only [ControlFlow.done.injEq] at this
      subst this
      intro hf y hm
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hm
      have : ¬ i.val < slots.val.length := by simpa using hn
      exact hI hf k (by omega) hk
  · intro z' hz
    try dsimp only at hz
    split at hz
    · rename_i hlt
      have hlt' : i.val < slots.val.length := by simpa using hlt
      obtain ⟨y, hy, hz⟩ := (bind_eq_ok _ _ _).mp hz
      obtain ⟨_, rfl⟩ := vidx_ok _ _ _ hy
      obtain ⟨i2, hi2, hz⟩ := (bind_eq_ok _ _ _).mp hz
      have e2 : i2 = IScalar.cast .I64 slots.val[i.val] := by simpa [lift] using hi2.symm
      subst e2
      obtain ⟨f1, hf1, hz⟩ := (bind_eq_ok _ _ _).mp hz
      obtain ⟨i3, hi3, hz⟩ := (bind_eq_ok _ _ _).mp hz
      have := Result.ok_injective hz
      simp only [ControlFlow.cont.injEq] at this
      subst this
      have e3 := add1_ok _ _ hi3
      refine ⟨⟨by simp only; omega, fun hf k hk hk' => ?_⟩, by simp only; omega⟩
      dsimp only at hf hk
      split at hf1
      · cases Result.ok_injective hf1; simp at hf
      · rename_i hne
        cases Result.ok_injective hf1
        by_cases hki : k = i.val
        · subst hki; exact hne
        · exact hI hf k (by omega) hk'
    · simp at hz

open BeamcProofs.CertCheck.SegprodGcInline (RootOf) in
/-- **A root `stub_row_roots` builds**: a `RootOf` the row, and a slot root's row entry is at no
save slot's offset (`slots`). -/
def StubRootOf (sp : Std.I64) (rs : List beamc_core.abi.StackMapRoot) (slots : List Std.I32)
    (ar : BeamcCore.Opt.ssa_sym.sym.Arena) (l : opt_verify.seg.Loc) : Prop :=
  RootOf sp rs ar l ∧ ∀ a w, l = .Mem a w → ∃ x ∈ rs, x.loc_kind = .StackSlot ∧
    0 ≤ x.reg_or_slot.val ∧ (∀ y ∈ slots, IScalar.cast .I64 y ≠ IScalar.cast .I64 x.reg_or_slot) ∧
    ∃ off ar0 ar0', sp + IScalar.cast .I64 x.reg_or_slot = ok off ∧
      mach_verify.segprod.sp_node ar0 off = ok (a, ar0') ∧
      BeamcProofs.CertCheck.AddSound.Grows ar0' ar

open BeamcProofs.CertCheck.SegprodGcInline (RootOf rootOf_grows) in
theorem stubRootOf_grows {sp : Std.I64} {rs : List beamc_core.abi.StackMapRoot} {slots : List Std.I32}
    {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena} (g : BeamcProofs.CertCheck.AddSound.Grows ar ar')
    {l : opt_verify.seg.Loc} (h : StubRootOf sp rs slots ar l) : StubRootOf sp rs slots ar' l := by
  refine ⟨rootOf_grows g h.1, fun a w e => ?_⟩
  obtain ⟨x, hx, hk, h0, hs, off, ar0, ar0', h1, h2, g0⟩ := h.2 a w e
  exact ⟨x, hx, hk, h0, hs, off, ar0, ar0', h1, h2, BeamcProofs.CertCheck.SegprodSound.grows_trans g0 g⟩

open BeamcProofs.CertCheck.SegprodGcInline (RootOf aidx_ok csr_idx) in
open BeamcProofs.CertCheck.SegprodSound (grows_refl' sp_node_at) in
/-- One entry of a safepoint row in `stub_row_roots` (its loop body's `match`): as `root_step`,
and a stack slot at a save slot's offset is skipped. -/
theorem stub_root_step {sp : Std.I64} {rs : List beamc_core.abi.StackMapRoot}
    {slots : alloc.vec.Vec Std.I32} {x : beamc_core.abi.StackMapRoot}
    (hx : x ∈ rs) {ar ar2 : BeamcCore.Opt.ssa_sym.sym.Arena} {rts rts2 : alloc.vec.Vec opt_verify.seg.Loc}
    (h : (match x.loc_kind with
      | beamc_core.abi.GcLocKind.PhysReg =>
        do
        let idx ← lift (IScalar.cast .I64 x.reg_or_slot)
        let v ←
          if idx >= 0#i64
          then
            do
            let i2 ← lift (IScalar.hcast .Usize idx)
            let s ← lift (Array.to_slice mach.X86_CSR)
            let i3 := Slice.len s
            if i2 < i3
            then
              let i4 ← lift (IScalar.hcast .Usize idx)
              let i5 ← Array.index_usize mach.X86_CSR i4
              let i6 ← lift (UScalar.cast .U32 i5)
              alloc.vec.Vec.push rts (opt_verify.seg.Loc.Reg i6)
            else
              alloc.vec.Vec.push rts (opt_verify.seg.Loc.Reg
                opt_verify.seg.NONE)
          else
            alloc.vec.Vec.push rts (opt_verify.seg.Loc.Reg
              opt_verify.seg.NONE)
        ok (ar, v)
      | beamc_core.abi.GcLocKind.StackSlot =>
        do
        let i2 ← lift (IScalar.cast .I64 x.reg_or_slot)
        if i2 < 0#i64
        then
          let roots2 ←
            alloc.vec.Vec.push rts (opt_verify.seg.Loc.Reg
              opt_verify.seg.NONE)
          ok (ar, roots2)
        else
          let i3 ← lift (IScalar.cast .I64 x.reg_or_slot)
          let b ← mach_verify.segprod.has_off slots i3
          if b
          then ok (ar, rts)
          else
            let i4 ← lift (IScalar.cast .I64 x.reg_or_slot)
            let i5 ← sp + i4
            let (a, ar2) ← mach_verify.segprod.sp_node ar i5
            let roots2 ←
              alloc.vec.Vec.push rts (opt_verify.seg.Loc.Mem a 8#u8)
            ok (ar2, roots2)
      | beamc_core.abi.GcLocKind.SavedCsrMask => ok (ar, rts)) = ok (ar2, rts2)) :
    BeamcProofs.CertCheck.AddSound.Grows ar ar2 ∧
      ∀ l ∈ rts2.val, l ∈ rts.val ∨ StubRootOf sp rs slots.val ar2 l := by
  have regOnly : ∀ r : Std.U32, RootOf sp rs ar (.Reg r) → StubRootOf sp rs slots.val ar (.Reg r) :=
    fun r hr => ⟨hr, fun a w e => by cases e⟩
  cases hk : x.loc_kind <;> rw [hk] at h <;> simp only [lift, bind_ok] at h
  · -- PhysReg
    obtain ⟨v, hv, h⟩ := (bind_eq_ok _ _ _).mp h
    have e := Result.ok_injective h
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    refine ⟨grows_refl' _, ?_⟩
    have hval : (IScalar.cast .I64 x.reg_or_slot).val = x.reg_or_slot.val :=
      IScalar.val_mod_pow_greater_numBits _ _ (by decide)
    by_cases hc : IScalar.cast .I64 x.reg_or_slot ≥ 0#i64
    · rw [if_pos hc] at hv
      simp only [lift, bind_ok, Slice.len] at hv
      have h0 : 0 ≤ x.reg_or_slot.val := by
        have : (0 : Int) ≤ (IScalar.cast .I64 x.reg_or_slot).val := by
          have := hc; simp only [GE.ge, IScalar.le_equiv] at this; simpa using this
        omega
      have hu : (IScalar.hcast .Usize (IScalar.cast .I64 x.reg_or_slot)).val =
          x.reg_or_slot.val.toNat := by
        rw [IScalar.hcast_val_eq, hval]
        have := x.reg_or_slot.hBounds
        rw [Int.emod_eq_of_lt h0 (by
          rcases System.Platform.numBits_eq with e | e <;>
            simp [UScalarTy.numBits, IScalarTy.numBits, e] at this ⊢ <;> omega)]
      split at hv
      · rename_i hlt
        obtain ⟨i5, h5, hv⟩ := (bind_eq_ok _ _ _).mp hv
        obtain ⟨hi5, rfl⟩ := aidx_ok _ _ _ h5
        intro l hl
        rw [Ssa.push_ok _ _ _ hv] at hl
        rcases List.mem_append.mp hl with hl | hl
        · exact .inl hl
        · right
          simp only [List.mem_singleton] at hl
          subst hl
          refine regOnly _ (.inr ⟨x, hx, hk, h0, ?_⟩)
          rw [← hu]
          exact csr_idx _ hi5
      · intro l hl
        rw [Ssa.push_ok _ _ _ hv] at hl
        rcases List.mem_append.mp hl with hl | hl
        · exact .inl hl
        · simp only [List.mem_singleton] at hl; subst hl; exact .inr (regOnly _ (.inl rfl))
    · rw [if_neg hc] at hv
      intro l hl
      rw [Ssa.push_ok _ _ _ hv] at hl
      rcases List.mem_append.mp hl with hl | hl
      · exact .inl hl
      · simp only [List.mem_singleton] at hl; subst hl; exact .inr (regOnly _ (.inl rfl))
  · -- StackSlot
    split at h
    · obtain ⟨r2, hr2, h⟩ := (bind_eq_ok _ _ _).mp h
      have e := Result.ok_injective h
      simp only [Prod.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      refine ⟨grows_refl' _, fun l hl => ?_⟩
      rw [Ssa.push_ok _ _ _ hr2] at hl
      rcases List.mem_append.mp hl with hl | hl
      · exact .inl hl
      · simp only [List.mem_singleton] at hl; subst hl; exact .inr (regOnly _ (.inl rfl))
    · rename_i hc
      have h0 : 0 ≤ x.reg_or_slot.val := by
        have hval : (IScalar.cast .I64 x.reg_or_slot).val = x.reg_or_slot.val :=
          IScalar.val_mod_pow_greater_numBits _ _ (by decide)
        have : ¬ (IScalar.cast .I64 x.reg_or_slot).val < 0 := by
          intro hn; apply hc; simp only [IScalar.lt_equiv]; simpa using hn
        omega
      obtain ⟨b, hb, h⟩ := (bind_eq_ok _ _ _).mp h
      split at h
      · have e := Result.ok_injective h
        simp only [Prod.mk.injEq] at e
        obtain ⟨rfl, rfl⟩ := e
        exact ⟨grows_refl' _, fun l hl => .inl hl⟩
      · rename_i hbf
        have hb' : mach_verify.segprod.has_off slots (IScalar.cast .I64 x.reg_or_slot) = ok false := by
          cases b
          · exact hb
          · exact absurd rfl hbf
        have hnot := has_off_false hb'
        obtain ⟨i3, h3, h⟩ := (bind_eq_ok _ _ _).mp h
        obtain ⟨⟨a, ar3⟩, ha, h⟩ := (bind_eq_ok _ _ _).mp h
        obtain ⟨r2, hr2, h⟩ := (bind_eq_ok _ _ _).mp h
        have e := Result.ok_injective h
        simp only [Prod.mk.injEq] at e
        obtain ⟨rfl, rfl⟩ := e
        refine ⟨(sp_node_at ha).1, fun l hl => ?_⟩
        rw [Ssa.push_ok _ _ _ hr2] at hl
        rcases List.mem_append.mp hl with hl | hl
        · exact .inl hl
        · simp only [List.mem_singleton] at hl
          subst hl
          refine .inr ⟨⟨rfl, x, hx, hk, h0, i3, ar, _, h3, ha, grows_refl' _⟩, fun a' w' e' => ?_⟩
          cases e'
          exact ⟨x, hx, hk, h0, hnot, i3, ar, _, h3, ha, grows_refl' _⟩
  · -- SavedCsrMask
    have e := Result.ok_injective h
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    exact ⟨grows_refl' _, fun l hl => .inl hl⟩

open BeamcProofs.CertCheck.SegprodGcInline (RootOf) in
open BeamcProofs.CertCheck.SegprodSound (grows_refl' grows_trans) in
/-- **`stub_row_roots`**: it only grows the arena, and at an in-range safepoint every root it
builds is a `StubRootOf` the row (`Reg NONE` for the refused shapes). -/
theorem stub_row_roots_spec {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena} {safepoint : Std.U32} {sp : Std.I64}
    {slots : alloc.vec.Vec Std.I32} {roots : alloc.vec.Vec opt_verify.seg.Loc}
    (h : mach_verify.segprod.stub_row_roots mf ar safepoint sp slots = ok (roots, ar')) :
    BeamcProofs.CertCheck.AddSound.Grows ar ar' ∧
      (∀ hl : safepoint.val < mf.safepoints.val.length, ∀ l ∈ roots.val,
        StubRootOf sp (mf.safepoints.val[safepoint.val]).roots.val slots.val ar' l) := by
  have none1 : ∀ rs : alloc.vec.Vec opt_verify.seg.Loc,
      alloc.vec.Vec.push (alloc.vec.Vec.new opt_verify.seg.Loc)
        (opt_verify.seg.Loc.Reg opt_verify.seg.NONE) = ok rs →
      ∀ (srs : List beamc_core.abi.StackMapRoot) (a : BeamcCore.Opt.ssa_sym.sym.Arena),
        ∀ l ∈ rs.val, StubRootOf sp srs slots.val a l := by
    intro rs hrs srs a l hl
    rw [Ssa.push_ok _ _ _ hrs] at hl
    simp at hl; subst hl
    exact ⟨.inl rfl, fun a w e => by cases e⟩
  unfold mach_verify.segprod.stub_row_roots at h
  obtain ⟨b, -, h⟩ := (bind_eq_ok _ _ _).mp h
  split at h
  · split at h
    · obtain ⟨rs, hrs, h⟩ := (bind_eq_ok _ _ _).mp h
      have e := Result.ok_injective h; simp only [Prod.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      exact ⟨grows_refl' _, fun _ => none1 _ hrs _ _⟩
    · simp only [lift, bind_ok, alloc.vec.Vec.len] at h
      split at h
      · obtain ⟨rs, hrs, h⟩ := (bind_eq_ok _ _ _).mp h
        have e := Result.ok_injective h; simp only [Prod.mk.injEq] at e
        obtain ⟨rfl, rfl⟩ := e
        exact ⟨grows_refl' _, fun _ => none1 _ hrs _ _⟩
      · obtain ⟨ms, hms, h⟩ := (bind_eq_ok _ _ _).mp h
        obtain ⟨hi, hms'⟩ := vidx_ok _ _ _ hms
        have hl' : safepoint.val < mf.safepoints.val.length := by
          have := hi; rwa [cast_usize_u32] at this
        have ems : ms = mf.safepoints.val[safepoint.val]'hl' := by
          rw [hms']; congr 1; exact cast_usize_u32 _
        have key : BeamcProofs.CertCheck.AddSound.Grows ar ar' ∧
            ∀ l ∈ roots.val, StubRootOf sp ms.roots.val slots.val ar' l := by
          generalize ms.roots = rs at h ⊢
          unfold mach_verify.segprod.stub_row_roots_loop at h
          refine loop_ind _ (fun x => rs.val.length - x.2.2.val)
            (fun x => BeamcProofs.CertCheck.AddSound.Grows ar x.1 ∧
              (∀ l ∈ x.2.1.val, StubRootOf sp rs.val slots.val x.1 l))
            (fun y => BeamcProofs.CertCheck.AddSound.Grows ar y.2 ∧
              ∀ l ∈ y.1.val, StubRootOf sp rs.val slots.val y.2 l)
            ?_ _ _ ⟨grows_refl' ar, by simp⟩ h
          rintro ⟨ar1, rts, i⟩ ⟨g1, hr⟩
          dsimp only
          unfold mach_verify.segprod.stub_row_roots_loop.body
          simp only [alloc.vec.Vec.len]
          constructor
          · intro y hy
            split at hy
            · obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
              obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
              obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
              simp at hy
            · have := Result.ok_injective hy
              simp only [ControlFlow.done.injEq] at this
              subst this
              exact ⟨g1, hr⟩
          · intro x' hx
            split at hx
            · obtain ⟨r, hrr, hx⟩ := (bind_eq_ok _ _ _).mp hx
              obtain ⟨hil, rfl⟩ := vidx_ok _ _ _ hrr
              have hmem : rs.val[i.val] ∈ rs.val := List.getElem_mem hil
              obtain ⟨⟨ar2, rts2⟩, h2, hx⟩ := (bind_eq_ok _ _ _).mp hx
              obtain ⟨i2, hi2, hx⟩ := (bind_eq_ok _ _ _).mp hx
              have := Result.ok_injective hx
              simp only [ControlFlow.cont.injEq] at this
              subst this
              have e2 := add1_ok _ _ hi2
              obtain ⟨g2, hnew⟩ := stub_root_step hmem h2
              refine ⟨⟨grows_trans g1 g2, fun l hl => ?_⟩, by simp only; omega⟩
              rcases hnew l hl with hl | hl
              · exact stubRootOf_grows g2 (hr l hl)
              · exact hl
            · simp at hx
        refine ⟨key.1, fun _ l hl2 => ?_⟩
        have := key.2 l hl2
        rw [ems] at this
        exact this
  · obtain ⟨rs, hrs, h⟩ := (bind_eq_ok _ _ _).mp h
    have e := Result.ok_injective h; simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    exact ⟨grows_refl' _, fun _ => none1 _ hrs _ _⟩

/-! ## `stub_slots_ok`: a row slot is a save slot or apart from all -/

/-- What a row slot `q` and a save slot `o` may be (`stub_slots_ok`): the same offset, or apart. -/
def SlotOkWith (q o : Std.I64) : Prop := q = o ∨ mach_verify.segprod.slot_overlaps q o = ok false

theorem stub_slots_ok_loop1_loop0_spec {v : alloc.vec.Vec Std.I32} {q : Std.I64} {ok1 : Bool} {j : Std.Usize}
    (h : mach_verify.segprod.stub_slots_ok_loop1_loop0 v ok1 q j = ok true) :
    ok1 = true ∧ ∀ k (hk : k < v.val.length), j.val ≤ k → SlotOkWith q (IScalar.cast .I64 v.val[k]) := by
  unfold mach_verify.segprod.stub_slots_ok_loop1_loop0 at h
  refine loop_ind _ (fun z => v.val.length - z.2.val)
    (fun z => (z.1 = true → ok1 = true) ∧ z.2.val ≥ j.val ∧
      (z.1 = true → ∀ k (hk : k < v.val.length), j.val ≤ k → k < z.2.val →
        SlotOkWith q (IScalar.cast .I64 v.val[k])))
    (fun y => y = true → ok1 = true ∧ ∀ k (hk : k < v.val.length), j.val ≤ k →
      SlotOkWith q (IScalar.cast .I64 v.val[k])) ?_ _ _
    ⟨id, le_refl _, fun _ k _ h1 h2 => absurd h2 (by simp only at h2 ⊢; omega)⟩ h rfl
  rintro ⟨o1, jj⟩ ⟨hok, hj, hI⟩
  dsimp only at hok hj hI ⊢
  unfold mach_verify.segprod.stub_slots_ok_loop1_loop0.body
  simp only [alloc.vec.Vec.len]
  constructor
  · intro y hy
    split at hy
    · obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
      obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
      obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
      obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
      simp at hy
    · rename_i hge
      have := Result.ok_injective hy
      simp only [ControlFlow.done.injEq] at this
      subst this
      intro ht
      refine ⟨hok ht, fun k hk hjk => hI ht k hk hjk ?_⟩
      have : ¬ jj.val < v.val.length := by simpa using hge
      omega
  · intro z' hz
    split at hz
    · rename_i hlt
      have hlt' : jj.val < v.val.length := by simpa using hlt
      obtain ⟨i1, hi1, hz⟩ := (bind_eq_ok _ _ _).mp hz
      obtain ⟨_, rfl⟩ := vidx_ok _ _ _ hi1
      obtain ⟨o, ho, hz⟩ := (bind_eq_ok _ _ _).mp hz
      have eo : o = IScalar.cast .I64 v.val[jj.val] := by simpa [lift] using ho.symm
      subst eo
      obtain ⟨o2, ho2, hz⟩ := (bind_eq_ok _ _ _).mp hz
      obtain ⟨j1, hj1, hz⟩ := (bind_eq_ok _ _ _).mp hz
      have := Result.ok_injective hz
      simp only [ControlFlow.cont.injEq] at this
      subst this
      have e1 := add1_ok _ _ hj1
      -- the new flag: `o2 = true` only if `o1 = true` and this slot is fine
      have hstep : o2 = true → o1 = true ∧ SlotOkWith q (IScalar.cast .I64 v.val[jj.val]) := by
        intro ht
        split at ho2
        · rename_i hne
          obtain ⟨b, hb, ho2⟩ := (bind_eq_ok _ _ _).mp ho2
          split at ho2
          · cases Result.ok_injective ho2; cases ht
          · rename_i hbf
            cases Result.ok_injective ho2
            refine ⟨ht, .inr ?_⟩
            cases b
            · exact hb
            · exact absurd rfl hbf
        · rename_i heq
          cases Result.ok_injective ho2
          refine ⟨ht, .inl ?_⟩
          apply IScalar.eq_of_val_eq
          rw [cast_i64_val']
          simpa using heq
      refine ⟨⟨fun ht => hok (hstep ht).1, by simp only; omega, fun ht k hk hjk hk2 => ?_⟩,
        by simp only; omega⟩
      dsimp only at ht hk2
      rcases Nat.lt_or_ge k jj.val with hkj | hkj
      · exact hI (hstep ht).1 k hk hjk hkj
      · have : k = jj.val := by omega
        subst this; exact (hstep ht).2
    · simp at hz

theorem stub_slots_ok_loop1_spec {v : alloc.vec.Vec Std.I32} {ok1 : Bool}
    {rs : alloc.vec.Vec beamc_core.abi.StackMapRoot}
    (h : mach_verify.segprod.stub_slots_ok_loop1 v ok1 rs 0#usize = ok true) :
    ok1 = true ∧ ∀ e ∈ rs.val, e.loc_kind = .StackSlot → ∀ y ∈ v.val,
      SlotOkWith (IScalar.cast .I64 e.reg_or_slot) (IScalar.cast .I64 y) := by
  unfold mach_verify.segprod.stub_slots_ok_loop1 at h
  refine loop_ind _ (fun z => rs.val.length - z.2.val)
    (fun z => (z.1 = true → ok1 = true) ∧
      (z.1 = true → ∀ k (hk : k < rs.val.length), k < z.2.val → rs.val[k].loc_kind = .StackSlot →
        ∀ y ∈ v.val, SlotOkWith (IScalar.cast .I64 rs.val[k].reg_or_slot) (IScalar.cast .I64 y)))
    (fun y => y = true → ok1 = true ∧ ∀ e ∈ rs.val, e.loc_kind = .StackSlot → ∀ y ∈ v.val,
      SlotOkWith (IScalar.cast .I64 e.reg_or_slot) (IScalar.cast .I64 y)) ?_ _ _
    ⟨id, fun _ k _ h2 => absurd h2 (by simp)⟩ h rfl
  rintro ⟨o1, i⟩ ⟨hok, hI⟩
  dsimp only at hok hI ⊢
  unfold mach_verify.segprod.stub_slots_ok_loop1.body
  simp only [alloc.vec.Vec.len]
  constructor
  · intro y hy
    split at hy
    · obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
      split at hy <;>
      first
        | (obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy; simp at hy)
        | (obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
           obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
           obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy; simp at hy)
    · rename_i hge
      have := Result.ok_injective hy
      simp only [ControlFlow.done.injEq] at this
      subst this
      intro ht
      refine ⟨hok ht, fun e he hk y hy => ?_⟩
      obtain ⟨k, hk', rfl⟩ := List.getElem_of_mem he
      have : ¬ i.val < rs.val.length := by simpa using hge
      exact hI ht k hk' (by omega) hk y hy
  · intro z' hz
    split at hz
    · rename_i hlt
      have hlt' : i.val < rs.val.length := by simpa using hlt
      obtain ⟨smr, hsmr, hz⟩ := (bind_eq_ok _ _ _).mp hz
      obtain ⟨_, rfl⟩ := vidx_ok _ _ _ hsmr
      split at hz
      · rename_i hkind
        obtain ⟨i2, hi2, hz⟩ := (bind_eq_ok _ _ _).mp hz
        have := Result.ok_injective hz
        simp only [ControlFlow.cont.injEq] at this
        subst this
        have e2 := add1_ok _ _ hi2
        refine ⟨⟨hok, fun ht k hk hk2 hss => ?_⟩, by simp only; omega⟩
        dsimp only at ht hk2
        rcases Nat.lt_or_ge k i.val with hki | hki
        · exact hI ht k hk hki hss
        · have : k = i.val := by omega
          subst this; rw [hkind] at hss; cases hss
      · rename_i hkind
        obtain ⟨q, hq, hz⟩ := (bind_eq_ok _ _ _).mp hz
        have eq : q = IScalar.cast .I64 rs.val[i.val].reg_or_slot := by simpa [lift] using hq.symm
        subst eq
        obtain ⟨o2, ho2, hz⟩ := (bind_eq_ok _ _ _).mp hz
        obtain ⟨i2, hi2, hz⟩ := (bind_eq_ok _ _ _).mp hz
        have := Result.ok_injective hz
        simp only [ControlFlow.cont.injEq] at this
        subst this
        have e2 := add1_ok _ _ hi2
        refine ⟨⟨fun ht => hok ?_, fun ht k hk hk2 hss => ?_⟩, by simp only; omega⟩
        · dsimp only at ht; rw [ht] at ho2; exact (stub_slots_ok_loop1_loop0_spec ho2).1
        · dsimp only at ht hk2
          rw [ht] at ho2
          obtain ⟨h1, h2⟩ := stub_slots_ok_loop1_loop0_spec ho2
          rcases Nat.lt_or_ge k i.val with hki | hki
          · exact hI h1 k hk hki hss
          · have : k = i.val := by omega
            subst this
            intro y hy
            obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hy
            exact h2 j hj (by simp)
      · rename_i hkind
        obtain ⟨i2, hi2, hz⟩ := (bind_eq_ok _ _ _).mp hz
        have := Result.ok_injective hz
        simp only [ControlFlow.cont.injEq] at this
        subst this
        have e2 := add1_ok _ _ hi2
        refine ⟨⟨hok, fun ht k hk hk2 hss => ?_⟩, by simp only; omega⟩
        dsimp only at ht hk2
        rcases Nat.lt_or_ge k i.val with hki | hki
        · exact hI ht k hk hki hss
        · have : k = i.val := by omega
          subst this; rw [hkind] at hss; cases hss
    · simp at hz

/-- **`stub_slots_ok`'s row half**: at an in-range safepoint, every stack-slot root of the row is
a save slot or apart from every save slot (`SlotOkWith`). -/
theorem stub_slots_ok_row {mf : BeamcCore.Mach.mach.PhysMachFunction} {stub : mach_verify.segprod.Stub}
    (h : mach_verify.segprod.stub_slots_ok mf stub = ok true) (hn : stub.sp ≠ opt_verify.seg.NONE)
    (hl : stub.sp.val < mf.safepoints.val.length) :
    ∀ e ∈ (mf.safepoints.val[stub.sp.val]).roots.val, e.loc_kind = .StackSlot → ∀ y ∈ stub.slots.val,
      SlotOkWith (IScalar.cast .I64 e.reg_or_slot) (IScalar.cast .I64 y) := by
  unfold mach_verify.segprod.stub_slots_ok at h
  simp only [lift, bind_ok] at h
  obtain ⟨v, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨i3, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨csr, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨⟨i4, v1, ok1⟩, h0, h⟩ := (bind_eq_ok _ _ _).mp h
  have hdone : i4 = stub.sp ∧ v1 = stub.slots := by
    unfold mach_verify.segprod.stub_slots_ok_loop0 at h0
    refine loop_ind _ (fun z => stub.slots.val.length - z.2.val) (fun _ => True)
      (fun y => y.1 = stub.sp ∧ y.2.1 = stub.slots) ?_ _ _ trivial h0
    rintro ⟨o, k⟩ -
    unfold mach_verify.segprod.stub_slots_ok_loop0.body
    simp only [alloc.vec.Vec.len]
    constructor
    · intro y hy
      split at hy
      · obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
        obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
        obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
        obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
        obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
        simp at hy
      · have := Result.ok_injective hy
        simp only [ControlFlow.done.injEq] at this
        subst this; exact ⟨rfl, rfl⟩
    · intro x' hx
      split at hx
      · rename_i hlt
        have hlt' : k.val < stub.slots.val.length := by simpa using hlt
        obtain ⟨_, -, hx⟩ := (bind_eq_ok _ _ _).mp hx
        obtain ⟨_, -, hx⟩ := (bind_eq_ok _ _ _).mp hx
        obtain ⟨_, -, hx⟩ := (bind_eq_ok _ _ _).mp hx
        obtain ⟨_, -, hx⟩ := (bind_eq_ok _ _ _).mp hx
        obtain ⟨k1, hk1, hx⟩ := (bind_eq_ok _ _ _).mp hx
        have := Result.ok_injective hx
        simp only [ControlFlow.cont.injEq] at this
        subst this
        have e1 := add1_ok _ _ hk1
        exact ⟨trivial, by simp only; omega⟩
      · simp at hx
  obtain ⟨rfl, rfl⟩ := hdone
  have hc1 : (stub.sp != opt_verify.seg.NONE) = true := by simpa [bne_iff_ne] using hn
  have hc2 : UScalar.cast .Usize stub.sp < alloc.vec.Vec.len mf.safepoints := by
    simp only [UScalar.lt_equiv, cast_usize_u32, alloc.vec.Vec.len_val]; simpa using hl
  simp [hc1, hc2] at h
  rw [if_neg (fun e => hn (UScalar.eq_of_val_eq e)), if_pos hl] at h
  obtain ⟨ms, hms, h⟩ := (bind_eq_ok _ _ _).mp h
  have ems : ms = mf.safepoints.val[stub.sp.val] := by
    unfold alloc.vec.Vec.index_usize at hms
    simp [cast_usize_u32, List.getElem?_eq_getElem hl] at hms
    first | exact hms.symm | exact hms
  rw [← ems]
  exact (stub_slots_ok_loop1_spec h).2

/-- What the roots and the kept registers of the stub's `Gc` step are (`roots`, built in `ar` up
to `ar'`): the register split `RegSplit` (`rr`, `kept`), and for a stack growth (`NONE`)
`gc_roots NONE`; for a safepoint the root registers `rr`, all of them, and otherwise only roots
of the row as `stub_row_roots` builds them: without the row's stack slots at a save slot's offset
(compared by offset): the stub overwrites its save slots, so no word is carried there (STUB-SLOT). -/
def StubRoots (p : mach_verify.segprod.Prod) (mf : BeamcCore.Mach.mach.PhysMachFunction)
    (ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena) (s : Std.I64) (stub : mach_verify.segprod.Stub)
    (roots kept : alloc.vec.Vec opt_verify.seg.Loc) : Prop :=
  ∃ rr, mach_verify.segprod.stub_reg_split mf stub = ok (rr, kept) ∧ RegSplit mf stub rr kept ∧
  ((stub.sp = opt_verify.seg.NONE ∧
      mach_verify.segprod.gc_roots p mf ar opt_verify.seg.NONE s = ok (roots, ar')) ∨
  (stub.sp ≠ opt_verify.seg.NONE ∧ ∃ more,
    mach_verify.segprod.stub_row_roots mf ar stub.sp s stub.slots = ok (more, ar') ∧
    (∀ l ∈ roots.val, l ∈ rr.val ∨ l ∈ more.val) ∧ (∀ l ∈ rr.val, l ∈ roots.val) ∧
    (∀ r : Std.U32, r ∉ stub.regs.val → opt_verify.seg.Loc.Reg r ∈ more.val →
      opt_verify.seg.Loc.Reg r ∈ roots.val)))

theorem stub_gc_roots_spec {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena} {s : Std.I64} {stub : mach_verify.segprod.Stub}
    {rr roots : alloc.vec.Vec opt_verify.seg.Loc}
    (h : mach_verify.segprod.stub_gc_roots mf ar s stub rr = ok (roots, ar')) :
    ∃ more, mach_verify.segprod.stub_row_roots mf ar stub.sp s stub.slots = ok (more, ar') ∧
    (∀ l ∈ roots.val, l ∈ rr.val ∨ l ∈ more.val) ∧ (∀ l ∈ rr.val, l ∈ roots.val) ∧
    (∀ r : Std.U32, r ∉ stub.regs.val → opt_verify.seg.Loc.Reg r ∈ more.val →
      opt_verify.seg.Loc.Reg r ∈ roots.val) := by
  unfold mach_verify.segprod.stub_gc_roots at h
  obtain ⟨⟨more, ar1⟩, h1, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨rs, h3, h⟩ := (bind_eq_ok _ _ _).mp h
  have e := Result.ok_injective h
  simp only [Prod.mk.injEq] at e
  obtain ⟨rfl, rfl⟩ := e
  obtain ⟨m1, m2⟩ := stub_gc_roots_loop0_spec h3
  exact ⟨more, h1, m1, m2, fun _ hv hm => stub_gc_roots_loop0_reg hv hm h3⟩

/-- **Where a branch not taken goes on** (`falls_to`): the op right after `pos` is `Label l`, or
`Jmp l` (left by tail merging). -/
def GoesOnAt (ops : List beamc_core.mach.MachOp) (pos : Nat) (l : Std.U32) : Prop :=
  ops[pos + 1]? = some (.Label l) ∨ ops[pos + 1]? = some (.Jmp l)

theorem falls_to_true {mf : BeamcCore.Mach.mach.PhysMachFunction} {pos : Std.Usize} {l : Std.U32}
    (h : mach_verify.segprod.falls_to mf pos l = ok true) : GoesOnAt mf.ops.val pos.val l := by
  unfold mach_verify.segprod.falls_to at h
  obtain ⟨i, hi, h⟩ := (bind_eq_ok _ _ _).mp h
  have iv : i.val = pos.val + 1 := by
    have := UScalar.add_equiv pos 1#usize; rw [hi] at this; simp at this; omega
  try dsimp only at h
  split at h
  · obtain ⟨mo, hmo, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨hlt, rfl⟩ := vidx_ok _ _ _ hmo
    have hget : mf.ops.val[pos.val + 1]? = some mf.ops.val[i.val] := by
      rw [← iv]; exact List.getElem?_eq_getElem hlt
    unfold GoesOnAt
    rw [hget]
    cases hm : mf.ops.val[i.val] <;> rw [hm] at h <;> (try (simp at h; done))
    · rename_i x
      have e := Result.ok_injective h
      exact .inl (by rw [show x = l by simpa using e])
    · rename_i x
      have e := Result.ok_injective h
      exact .inr (by rw [show x = l by simpa using e])
  · simp at h

set_option maxHeartbeats 3000000 in
/-- **T6, the `jcc` stub arm** (`segprod.rs` `jcc`, `stub_at` finds a stub at `label`): when `jcc`
returns `Ok`, a collecting stub has an in-range safepoint, the stub's slots passed `stub_slots_ok`
(below the CSR save slots, and each safepoint slot root is a save slot or apart from all), the
branch not taken goes on at `stub.back`, where the stub jumps back to (`GoesOnAt`, `falls_to`; at
both exits of the arm), and the producer emitted one Float clobber step followed by
`Gc{stub.sp, roots, kept, room}` (`StubGc`), `room` from `heap_room` and `roots` / `kept` as
`StubRoots` says, the returned arena the one the roots were built in. -/
theorem jcc_stub_gc {p : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {pos : Std.Usize} {s : Std.I64}
    {cond : beamc_core.mach.Cond} {label : Std.U32} {on_path : alloc.vec.Vec Std.U32}
    {first prev : Std.U32} {sub : alloc.vec.Vec mach_verify.segprod.Task}
    {stub : mach_verify.segprod.Stub} {o p' ar' first' prev' sub'}
    (hst : mach_verify.segprod.stub_at p mf label = ok (some stub))
    (h : mach_verify.segprod.jcc p mf ar pos s cond label on_path first prev sub =
      ok (.Ok o, p', ar', first', prev', sub')) :
    ∃ roots kept, StubGc p p' mf pos stub roots kept prev' ∧ StubRoots p mf ar ar' s stub roots kept ∧
      mach_verify.segprod.stub_slots_ok mf stub = ok true ∧
      (stub.collects = true → stub.sp ≠ opt_verify.seg.NONE ∧ stub.sp.val < mf.safepoints.val.length) ∧
      GoesOnAt mf.ops.val pos.val stub.back := by
  unfold mach_verify.segprod.jcc at h
  obtain ⟨o0, ho, h⟩ := (bind_eq_ok _ _ _).mp h
  rw [hst] at ho
  cases Result.ok_injective ho
  dsimp only at h
  have fin : ∀ (rr kept : alloc.vec.Vec opt_verify.seg.Loc) (ar1 : BeamcCore.Opt.ssa_sym.sym.Arena)
      (roots : alloc.vec.Vec opt_verify.seg.Loc),
      mach_verify.segprod.stub_reg_split mf stub = ok (rr, kept) →
      mach_verify.segprod.stub_roots p mf ar s stub rr = ok (roots, ar1) →
      ar' = ar1 → StubRoots p mf ar ar' s stub roots kept := by
    intro rr kept ar1 roots hsplit hroots e
    subst e
    refine ⟨rr, hsplit, stub_reg_split_spec hsplit, ?_⟩
    unfold mach_verify.segprod.stub_roots at hroots
    split at hroots
    · rename_i hn
      exact .inl ⟨hn, hroots⟩
    · rename_i hn
      exact .inr ⟨hn, stub_gc_roots_spec hroots⟩
  by_cases hc : stub.collects = true
  · rw [if_pos hc] at h
    split at h
    · simp at h
    · rename_i hn
      obtain ⟨i, hi, h⟩ := (bind_eq_ok _ _ _).mp h
      try dsimp only at h
      split at h
      · simp at h
      · rename_i hlt
        obtain ⟨b, hb, h⟩ := (bind_eq_ok _ _ _).mp h
        cases b with
        | false => simp at h
        | true =>
          simp only [↓reduceIte] at h
          obtain ⟨b1, hb1, h⟩ := (bind_eq_ok _ _ _).mp h
          cases b1
          · simp at h
          replace hb1 := falls_to_true hb1
          simp only [↓reduceIte] at h
          obtain ⟨⟨rr, kept⟩, hsplit, h⟩ := (bind_eq_ok _ _ _).mp h
          obtain ⟨⟨roots, ar1⟩, hroots, h⟩ := (bind_eq_ok _ _ _).mp h
          obtain ⟨keep, -, h⟩ := (bind_eq_ok _ _ _).mp h
          obtain ⟨hs, e⟩ := stub_tail_gc h
          refine ⟨roots, kept, hs, fin rr kept ar1 roots hsplit hroots e, hb, fun _ => ⟨hn, ?_⟩, hb1⟩
          have e' : i.val = stub.sp.val := by
            have := (Result.ok_injective hi).symm
            rw [this]; exact cast_usize_u32 stub.sp
          have : ¬ i.val ≥ mf.safepoints.val.length := by
            simpa [GE.ge, UScalar.le_equiv, alloc.vec.Vec.len] using hlt
          omega
  · rw [if_neg hc] at h
    obtain ⟨b, hb, h⟩ := (bind_eq_ok _ _ _).mp h
    cases b with
    | false => simp at h
    | true =>
      simp only [↓reduceIte] at h
      obtain ⟨b1, hb1, h⟩ := (bind_eq_ok _ _ _).mp h
      cases b1
      · simp at h
      replace hb1 := falls_to_true hb1
      simp only [↓reduceIte] at h
      obtain ⟨⟨rr, kept⟩, hsplit, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨⟨roots, ar1⟩, hroots, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨keep, -, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨hs, e⟩ := stub_tail_gc h
      exact ⟨roots, kept, hs, fin rr kept ar1 roots hsplit hroots e, hb, fun e => (hc e).elim, hb1⟩

/-! ## E2-ROOM: the room the stub's `Gc` step guarantees -/

/-- **The registers of an accepted heap check** (`segprod.rs` `heap_check_regs`): two registers, neither the heap
register nor `ctx`. -/
theorem heap_check_regs_true {p : mach_verify.segprod.Prod} {t l : Std.U8}
    (h : mach_verify.segprod.heap_check_regs p t l = ok true) :
    t ≠ l ∧ t ≠ p.ri.heap ∧ l ≠ p.ri.heap ∧ t ≠ p.ri.ctx ∧ l ≠ p.ri.ctx := by
  unfold mach_verify.segprod.heap_check_regs at h
  repeat' split at h
  all_goals simp_all [bne_iff_ne]

/-- **E2-ROOM, the producer side** (`segprod.rs` `heap_room`): a nonzero `room` comes only from a
`GcAlloc` stub asking for `w` words (`alloc_words = some w`) behind the exact inline heap check
`Lea t, [heap + off]; Load l, [ctx + lim]; CmpRR t, l; Jcc Ugt _` at `pos - 3 .. pos`, with `lim`
the context's `HEAP_LIMIT` offset, `0 < off`, `off = 8 w` (`saturating_mul`, so with no saturation
below `2^31`) and `room` the `u32` cast of the unchecked `8 w` (which did not overflow). -/
theorem heap_room_full {p : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {pos : Std.Usize} {stub : mach_verify.segprod.Stub} {room : Std.U32}
    (h : mach_verify.segprod.heap_room p mf pos stub = ok room) (hne : room ≠ 0#u32) :
    (∃ w : Std.U64, stub.alloc_words = some w ∧ 3 ≤ pos.val ∧
    ∃ (t l : Std.U8) (off lim : Std.I32) (lab : Std.U32),
      mf.ops.val[pos.val - 3]? = some (.Lea t p.ri.heap off) ∧
      mf.ops.val[pos.val - 2]? = some (.Load l p.ri.ctx lim) ∧
      mf.ops.val[pos.val - 1]? = some (.CmpRR t l) ∧
      mf.ops.val[pos.val]? = some (.Jcc .Ugt lab) ∧
      lim.val = abi.CTX_OFF_HEAP_LIMIT.val ∧ 0 < off.val ∧
      core.num.U64.saturating_mul w 8#u64 = ok (IScalar.hcast .U64 off) ∧
      ∃ n : Std.U64, w * 8#u64 = ok n ∧ room = UScalar.cast .U32 n) ∧
    ∀ (t l : Std.U8) (off lim : Std.I32), mf.ops.val[pos.val - 3]? = some (.Lea t p.ri.heap off) →
      mf.ops.val[pos.val - 2]? = some (.Load l p.ri.ctx lim) →
      t ≠ l ∧ t ≠ p.ri.heap ∧ l ≠ p.ri.heap ∧ t ≠ p.ri.ctx ∧ l ≠ p.ri.ctx := by
  unfold mach_verify.segprod.heap_room at h
  split at h
  · exact (hne (Result.ok_injective h).symm).elim
  · rename_i w hw
    split at h
    · exact (hne (Result.ok_injective h).symm).elim
    · rename_i hp
      have hp3 : 3 ≤ pos.val := by
        have : ¬ pos.val < 3 := by simpa using hp
        omega
      obtain ⟨i, hi, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨mo, hmo, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨ok1, hok, h⟩ := (bind_eq_ok _ _ _).mp h
      cases ok1 with
      | false => exact (hne (Result.ok_injective h).symm).elim
      | true =>
        simp only [↓reduceIte] at h
        obtain ⟨i1, hi1, h⟩ := (bind_eq_ok _ _ _).mp h
        have hroom := Result.ok_injective h
        have iv : i.val = pos.val - 3 := by
          have := UScalar.sub_equiv pos 3#usize; rw [hi] at this; simp at this; omega
        obtain ⟨hlt, rfl⟩ := vidx_ok _ _ _ hmo
        cases hm : mf.ops.val[i.val] <;> rw [hm] at hok <;> (try (simp at hok; done))
        rename_i t base off
        obtain ⟨j, hj, hok⟩ := (bind_eq_ok _ _ _).mp hok
        obtain ⟨mo1, hmo1, hok⟩ := (bind_eq_ok _ _ _).mp hok
        obtain ⟨hlt1, rfl⟩ := vidx_ok _ _ _ hmo1
        have jv : j.val = pos.val - 2 := by
          have := UScalar.sub_equiv pos 2#usize; rw [hj] at this; simp at this; omega
        cases hm1 : mf.ops.val[j.val] <;> rw [hm1] at hok <;> (try (simp at hok; done))
        rename_i l c lim
        obtain ⟨k, hk, hok⟩ := (bind_eq_ok _ _ _).mp hok
        obtain ⟨mo2, hmo2, hok⟩ := (bind_eq_ok _ _ _).mp hok
        obtain ⟨hlt2, rfl⟩ := vidx_ok _ _ _ hmo2
        have kv : k.val = pos.val - 1 := by
          have := UScalar.sub_equiv pos 1#usize; rw [hk] at this; simp at this; omega
        cases hm2 : mf.ops.val[k.val] <;> rw [hm2] at hok <;> (try (simp at hok; done))
        rename_i a b
        obtain ⟨mo3, hmo3, hok⟩ := (bind_eq_ok _ _ _).mp hok
        obtain ⟨hlt3, rfl⟩ := vidx_ok _ _ _ hmo3
        cases hm3 : mf.ops.val[pos.val] <;> rw [hm3] at hok <;> (try (simp at hok; done))
        rename_i c1 lab
        cases c1 <;> (try (simp at hok; done))
        simp only [↓reduceIte] at hok
        split at hok
        · rename_i hb
          split at hok
          · rename_i hc
            obtain ⟨i3, hi3, hok⟩ := (bind_eq_ok _ _ _).mp hok
            obtain ⟨i4, hi4, hok⟩ := (bind_eq_ok _ _ _).mp hok
            split at hok
            · rename_i hl
              split at hok
              · rename_i ha
                split at hok
                · rename_i hbl
                  obtain ⟨bg, hbg, hok⟩ := (bind_eq_ok _ _ _).mp hok
                  cases bg
                  · simp at hok
                  simp only [↓reduceIte] at hok
                  split at hok
                  · rename_i hoff
                    obtain ⟨i5, hi5, hok⟩ := (bind_eq_ok _ _ _).mp hok
                    obtain ⟨i6, hi6, hok⟩ := (bind_eq_ok _ _ _).mp hok
                    have he : i5 = i6 := by simpa using hok
                    subst hb hc ha hbl
                    have hregs := heap_check_regs_true hbg
                    refine ⟨⟨w, hw, hp3, a, b, off, lim, lab, ?_, ?_, ?_, ?_, ?_, ?_, ?_, i1, hi1, hroom.symm⟩,
                      fun t' l' off' lim' e1 e2 => ?_⟩
                    · rw [← iv, List.getElem?_eq_getElem hlt, hm]
                    · rw [← jv, List.getElem?_eq_getElem hlt1, hm1]
                    · rw [← kv, List.getElem?_eq_getElem hlt2, hm2]
                    · rw [List.getElem?_eq_getElem hlt3, hm3]
                    · have e3 : i3 = IScalar.cast .I64 lim := by simpa [lift] using hi3.symm
                      have e4 : i4 = IScalar.cast .I64 abi.CTX_OFF_HEAP_LIMIT := by
                        simpa [lift] using hi4.symm
                      have := congrArg (fun x : Std.I64 => x.val) hl
                      simp only [e3, e4, cast_i64_val'] at this
                      exact this
                    · scalar_tac
                    · have e5 : i5 = IScalar.hcast .U64 off := by simpa [lift] using hi5.symm
                      rw [hi6, ← he, e5]
                    · rw [← iv, List.getElem?_eq_getElem hlt, hm] at e1
                      rw [← jv, List.getElem?_eq_getElem hlt1, hm1] at e2
                      cases e1
                      cases e2
                      exact hregs
                  · simp at hok
                · simp at hok
              · simp at hok
            · simp at hok
          · simp at hok
        · simp at hok

/-- `heap_room_full` without the check's registers. -/
theorem heap_room_spec {p : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {pos : Std.Usize} {stub : mach_verify.segprod.Stub} {room : Std.U32}
    (h : mach_verify.segprod.heap_room p mf pos stub = ok room) (hne : room ≠ 0#u32) :
    ∃ w : Std.U64, stub.alloc_words = some w ∧ 3 ≤ pos.val ∧
    ∃ (t l : Std.U8) (off lim : Std.I32) (lab : Std.U32),
      mf.ops.val[pos.val - 3]? = some (.Lea t p.ri.heap off) ∧
      mf.ops.val[pos.val - 2]? = some (.Load l p.ri.ctx lim) ∧
      mf.ops.val[pos.val - 1]? = some (.CmpRR t l) ∧
      mf.ops.val[pos.val]? = some (.Jcc .Ugt lab) ∧
      lim.val = abi.CTX_OFF_HEAP_LIMIT.val ∧ 0 < off.val ∧
      core.num.U64.saturating_mul w 8#u64 = ok (IScalar.hcast .U64 off) ∧
      ∃ n : Std.U64, w * 8#u64 = ok n ∧ room = UScalar.cast .U32 n :=
  (heap_room_full h hne).1

/-- **The heap check of a nonzero room compares two registers that are neither the heap register nor `ctx`.** -/
theorem heap_room_regs {p : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {pos : Std.Usize} {stub : mach_verify.segprod.Stub} {room : Std.U32}
    (h : mach_verify.segprod.heap_room p mf pos stub = ok room) (hne : room ≠ 0#u32) {t l : Std.U8} {off lim : Std.I32}
    (h1 : mf.ops.val[pos.val - 3]? = some (.Lea t p.ri.heap off))
    (h2 : mf.ops.val[pos.val - 2]? = some (.Load l p.ri.ctx lim)) :
    t ≠ l ∧ t ≠ p.ri.heap ∧ l ≠ p.ri.heap ∧ t ≠ p.ri.ctx ∧ l ≠ p.ri.ctx :=
  (heap_room_full h hne).2 t l off lim h1 h2

/-! ## The stub scan, one op at a time -/

/-- The fields of the stub scan an op leaves alone: all but `i`, `steps` and `ok`, as a record. -/
structure ScanKeep (sc sc' : mach_verify.segprod.StubScan) : Prop where
  hopped : sc'.hopped = sc.hopped
  called : sc'.called = sc.called
  gc_alloc : sc'.gc_alloc = sc.gc_alloc
  collects : sc'.collects = sc.collects
  has_words : sc'.has_words = sc.has_words
  words : sc'.words = sc.words
  sp : sc'.sp = sc.sp
  back : sc'.back = sc.back
  saves : sc'.saves = sc.saves
  loads : sc'.loads = sc.loads

/-- What a register move into argument register `dst` leaves alone (as `ScanKeep`), and the words read: into the second
argument register they are read no more. -/
structure ScanMove (p : mach_verify.segprod.Prod) (dst : Std.U8) (sc sc' : mach_verify.segprod.StubScan) : Prop where
  hopped : sc'.hopped = sc.hopped
  called : sc'.called = sc.called
  gc_alloc : sc'.gc_alloc = sc.gc_alloc
  collects : sc'.collects = sc.collects
  has_words : ∃ a1, p.ri.args.val[1]? = some a1 ∧ (dst = a1 → sc'.has_words = false) ∧
    (dst ≠ a1 → sc'.has_words = sc.has_words)
  words : sc'.words = sc.words
  sp : sc'.sp = sc.sp
  back : sc'.back = sc.back
  saves : sc'.saves = sc.saves
  loads : sc'.loads = sc.loads

/-- **What one accepted op of the stub scan is** (`segprod.rs` `stub_scan_op`), `sc → sc'`: before the
runtime call (`called = false`) a non-cut `Label`, a move into an argument register (`MovRI` into
the second one records the words a `GcAlloc` asks for, `MovRR` into it forgets them, `ScanMove`; either
sets `moved`), or a save `Store r, [sp + off]` with the slot 8-aligned and inside the frame, no argument move before it
(`moved = false`) and `r` none of `sp`, `ctx`, `heap`, `reds` and the x86 callee-saved registers
(`is_x86_csr`); the call itself, `CallRt Yield | GcAlloc` (its safepoint) or `GrowStack`
(`NONE`, with no save and no argument move before it); after it a non-cut `Label`, a restore
`Load r, [sp + off]`, or `Jmp`: into another stub's
shared restore tail once (no restore yet, a non-cut label with a position: the scan goes on after
that label) or back to `label` (`back`). Every other op is refused. -/
def ScanOp (p : mach_verify.segprod.Prod) (frame : Std.I64) (op : beamc_core.mach.MachOp)
    (sc sc' : mach_verify.segprod.StubScan) : Prop :=
  match op with
  | .Label x => mach_verify.segprod.cut_of p x = ok opt_verify.seg.NONE ∧ ScanKeep sc sc' ∧
      sc'.i.val = sc.i.val + 1 ∧ sc'.moved = sc.moved
  | .MovRR dst _ => sc.called = false ∧ mach_verify.segprod.is_arg_reg p dst = ok true ∧
      ScanMove p dst sc sc' ∧ sc'.i.val = sc.i.val + 1 ∧ sc'.moved = true
  | .MovRI dst imm => sc.called = false ∧ mach_verify.segprod.is_arg_reg p dst = ok true ∧
      (∃ a1, p.ri.args.val[1]? = some a1 ∧
        (dst = a1 → sc'.has_words = true ∧ sc'.words = imm) ∧
        (dst ≠ a1 → sc'.has_words = sc.has_words ∧ sc'.words = sc.words)) ∧
      sc'.hopped = sc.hopped ∧ sc'.called = sc.called ∧ sc'.gc_alloc = sc.gc_alloc ∧
      sc'.collects = sc.collects ∧ sc'.sp = sc.sp ∧ sc'.back = sc.back ∧
      sc'.saves = sc.saves ∧ sc'.loads = sc.loads ∧ sc'.i.val = sc.i.val + 1 ∧ sc'.moved = true
  | .Store src base off => sc.called = false ∧ base = p.ri.sp ∧ 0 ≤ off.val ∧
      off.val + 8 ≤ frame.val ∧
      sc'.saves.val = sc.saves.val ++ [(UScalar.cast .U32 src, off)] ∧
      sc'.hopped = sc.hopped ∧ sc'.called = sc.called ∧ sc'.gc_alloc = sc.gc_alloc ∧
      sc'.collects = sc.collects ∧ sc'.has_words = sc.has_words ∧ sc'.words = sc.words ∧
      sc'.sp = sc.sp ∧ sc'.back = sc.back ∧ sc'.loads = sc.loads ∧ sc'.i.val = sc.i.val + 1 ∧
      sc.moved = false ∧ sc'.moved = sc.moved ∧ src ≠ p.ri.sp ∧ src ≠ p.ri.ctx ∧ off.val % 8 = 0 ∧
      src ≠ p.ri.heap ∧ src ≠ p.ri.reds ∧
      mach_verify.segprod.is_x86_csr src = ok false
  | .Load dst base off => sc.called = true ∧ base = p.ri.sp ∧
      sc'.loads.val = sc.loads.val ++ [(UScalar.cast .U32 dst, off)] ∧
      sc'.hopped = sc.hopped ∧ sc'.called = sc.called ∧ sc'.gc_alloc = sc.gc_alloc ∧
      sc'.collects = sc.collects ∧ sc'.has_words = sc.has_words ∧ sc'.words = sc.words ∧
      sc'.sp = sc.sp ∧ sc'.back = sc.back ∧ sc'.saves = sc.saves ∧ sc'.i.val = sc.i.val + 1 ∧
      sc'.moved = sc.moved
  | .CallRt sym safepoint => sc.called = false ∧
      (mach.RtSym.Insts.CoreCmpPartialEqRtSym.eq sym .Yield = ok true ∨
        mach.RtSym.Insts.CoreCmpPartialEqRtSym.eq sym .GcAlloc = ok true) ∧ sc'.called = true ∧
      mach.RtSym.Insts.CoreCmpPartialEqRtSym.eq sym .GcAlloc = ok sc'.gc_alloc ∧
      sc'.collects = true ∧ sc'.sp = safepoint ∧
      sc'.hopped = sc.hopped ∧ sc'.has_words = sc.has_words ∧ sc'.words = sc.words ∧
      sc'.back = sc.back ∧ sc'.saves = sc.saves ∧ sc'.loads = sc.loads ∧ sc'.i.val = sc.i.val + 1 ∧
      sc'.moved = sc.moved
  | .GrowStack _ => sc.called = false ∧ sc'.called = true ∧ sc'.sp = opt_verify.seg.NONE ∧
      sc'.hopped = sc.hopped ∧ sc'.gc_alloc = sc.gc_alloc ∧ sc'.collects = sc.collects ∧
      sc'.has_words = sc.has_words ∧ sc'.words = sc.words ∧
      sc'.back = sc.back ∧ sc'.saves = sc.saves ∧ sc'.loads = sc.loads ∧ sc'.i.val = sc.i.val + 1 ∧
      sc'.moved = sc.moved ∧ sc.moved = false ∧ sc.saves.val = []
  | .Jmp label => sc.called = true ∧ sc'.moved = sc.moved ∧
      sc'.called = sc.called ∧ sc'.gc_alloc = sc.gc_alloc ∧ sc'.collects = sc.collects ∧
      sc'.has_words = sc.has_words ∧ sc'.words = sc.words ∧ sc'.sp = sc.sp ∧
      sc'.saves = sc.saves ∧ sc'.loads = sc.loads ∧
      ((sc.hopped = false ∧ sc.loads.val = [] ∧
          mach_verify.segprod.cut_of p label = ok opt_verify.seg.NONE ∧
          ∃ tgt, mach_verify.segprod.label_at p label = ok tgt ∧ tgt ≠ mach_verify.segprod.NOPOS ∧
            sc'.i.val = tgt.val + 1 ∧ sc'.hopped = true ∧ sc'.back = sc.back) ∨
        (sc'.i.val = sc.i.val + 1 ∧ sc'.hopped = sc.hopped ∧ sc'.back = label))
  | _ => False

theorem vec_is_empty {α} (v : alloc.vec.Vec α) {b : Bool} (h : alloc.vec.Vec.is_empty v = ok b)
    (hb : b = true) : v.val = [] := by
  subst hb
  simp [alloc.vec.Vec.is_empty] at h
  exact List.eq_nil_of_length_eq_zero (by simpa using h)

set_option maxHeartbeats 3000000 in
/-- **One op of the stub scan** that leaves it accepting (`ok`): the op is
in range, one more step is counted, and the op is one `ScanOp` allows (the scan's loop calls it
only on an accepting scan). -/
theorem stub_scan_op_ok {p : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {frame : Std.I64} {sc sc' : mach_verify.segprod.StubScan}
    (h : mach_verify.segprod.stub_scan_op p mf frame sc = ok sc') (hok : sc'.ok = true) :
    sc'.steps.val = sc.steps.val + 1 ∧
      ∃ op, mf.ops.val[sc.i.val]? = some op ∧ ScanOp p frame op sc sc' := by
  unfold mach_verify.segprod.stub_scan_op at h
  obtain ⟨st, hst, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨mo, hmo, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨op, hop, h⟩ := (bind_eq_ok _ _ _).mp h
  rw [clone_op] at hop
  cases Result.ok_injective hop
  obtain ⟨hlt, rfl⟩ := vidx_ok _ _ _ hmo
  obtain ⟨⟨i1, b, b1, b2, b3, b4, b5, b6, i2, i3, i4, v, v1⟩, hm, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨i5, hi5, h⟩ := (bind_eq_ok _ _ _).mp h
  cases Result.ok_injective h
  have e5 := add1_ok _ _ hi5
  have est : st.val = sc.steps.val + 1 := by
    have := UScalar.add_equiv sc.steps 1#u32; rw [hst] at this; simp at this; omega
  simp only at hok
  subst hok
  refine ⟨est, _, List.getElem?_eq_getElem hlt, ?_⟩
  · generalize mf.ops.val[sc.i.val] = op at hm ⊢
    have e1 : i5.val = i1.val + 1 := e5
    clear e5 hi5 hst hmo
    cases op with
    | Label x =>
      obtain ⟨c, hc, hm⟩ := (bind_eq_ok _ _ _).mp hm
      obtain ⟨b6, hb6, hm⟩ := (bind_eq_ok _ _ _).mp hm
      have hm := Result.ok_injective hm
      simp only [Prod.mk.injEq] at hm
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hm
      split at hb6
      · simp at hb6
      · rename_i hne
        have : c = opt_verify.seg.NONE := UScalar.eq_of_val_eq (by simpa [bne_iff_ne] using hne)
        subst this
        exact ⟨hc, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, e1, rfl⟩
    | MovRR dst src =>
      obtain ⟨b6, hb6, hm⟩ := (bind_eq_ok _ _ _).mp hm
      obtain ⟨a1, ha1, hm⟩ := (bind_eq_ok _ _ _).mp hm
      obtain ⟨b8, hb8, hm⟩ := (bind_eq_ok _ _ _).mp hm
      have hm := Result.ok_injective hm
      simp only [Prod.mk.injEq] at hm
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hm
      obtain ⟨hl1, rfl⟩ := vidx_ok _ _ _ ha1
      split at hb6
      · simp at hb6
      · rename_i hc
        obtain ⟨b7, hb7, hb6⟩ := (bind_eq_ok _ _ _).mp hb6
        split at hb6
        · rename_i h7
          subst h7
          refine ⟨by simpa using hc, hb7, ⟨rfl, rfl, rfl, rfl,
            ⟨_, List.getElem?_eq_getElem hl1, fun e => ?_, fun e => ?_⟩, rfl, rfl, rfl, rfl, rfl⟩, e1, rfl⟩
          · rw [if_pos e] at hb8
            exact (Result.ok_injective hb8).symm
          · rw [if_neg e] at hb8
            exact (Result.ok_injective hb8).symm
        · simp at hb6
    | MovRI dst imm =>
      obtain ⟨b6, hb6, hm⟩ := (bind_eq_ok _ _ _).mp hm
      obtain ⟨a1, ha1, hm⟩ := (bind_eq_ok _ _ _).mp hm
      obtain ⟨⟨b7, i6⟩, hb7, hm⟩ := (bind_eq_ok _ _ _).mp hm
      have hm := Result.ok_injective hm
      simp only [Prod.mk.injEq] at hm
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hm
      obtain ⟨hl1, rfl⟩ := vidx_ok _ _ _ ha1
      split at hb6
      · simp at hb6
      · rename_i hc
        obtain ⟨b8, hb8, hb6⟩ := (bind_eq_ok _ _ _).mp hb6
        split at hb6
        · rename_i h8
          subst h8
          refine ⟨by simpa using hc, hb8, ⟨_, List.getElem?_eq_getElem hl1, fun e => ?_, fun e => ?_⟩,
            rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, e1, rfl⟩
          · rw [if_pos e] at hb7
            have := Result.ok_injective hb7
            simp only [Prod.mk.injEq] at this
            try exact ⟨this.1.symm, this.2.symm⟩
          · rw [if_neg e] at hb7
            have := Result.ok_injective hb7
            simp only [Prod.mk.injEq] at this
            try exact ⟨this.1.symm, this.2.symm⟩
        · simp at hb6
    | Load dst base off =>
      obtain ⟨⟨b6, v2⟩, hb6, hm⟩ := (bind_eq_ok _ _ _).mp hm
      have hm := Result.ok_injective hm
      simp only [Prod.mk.injEq] at hm
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hm
      split at hb6
      · rename_i hc
        split at hb6
        · simp at hb6
        · rename_i hb
          obtain ⟨i6, hi6, hb6⟩ := (bind_eq_ok _ _ _).mp hb6
          obtain ⟨v3, hv3, hb6⟩ := (bind_eq_ok _ _ _).mp hb6
          have e := Result.ok_injective hb6
          simp only [Prod.mk.injEq] at e
          obtain ⟨-, rfl⟩ := e
          have e6 : i6 = UScalar.cast .U32 dst := by simpa [lift] using hi6.symm
          subst e6
          exact ⟨hc, UScalar.eq_of_val_eq (by simpa [bne_iff_ne] using hb), Ssa.push_ok _ _ _ hv3, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
            rfl, e1, rfl⟩
      · simp at hb6
    | Store src base off =>
      obtain ⟨i6, hi6, hm⟩ := (bind_eq_ok _ _ _).mp hm
      obtain ⟨inf, hinf, hm⟩ := (bind_eq_ok _ _ _).mp hm
      obtain ⟨⟨b6, v2⟩, hb6, hm⟩ := (bind_eq_ok _ _ _).mp hm
      have hm := Result.ok_injective hm
      simp only [Prod.mk.injEq] at hm
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hm
      have e6 : i6 = IScalar.cast .I64 off := by simpa [lift] using hi6.symm
      subst e6
      split at hb6
      · simp at hb6
      · rename_i hc
        split at hb6
        · simp at hb6
        · rename_i hmv
          split at hb6
          · simp at hb6
          · rename_i hb
            split at hb6
            · rename_i hin
              subst hin
              split at hb6
              · simp at hb6
              · rename_i hsp
                split at hb6
                · simp at hb6
                · rename_i hctx
                  split at hb6
                  · simp at hb6
                  rename_i hheap
                  split at hb6
                  · simp at hb6
                  rename_i hreds
                  obtain ⟨b8, hb8, hb6⟩ := (bind_eq_ok _ _ _).mp hb6
                  split at hb6
                  · simp at hb6
                  rename_i hcsr
                  have hcsr' : mach_verify.segprod.is_x86_csr src = ok false := by
                    cases b8
                    · exact hb8
                    · exact absurd rfl hcsr
                  obtain ⟨i7, hi7, hb6⟩ := (bind_eq_ok _ _ _).mp hb6
                  obtain ⟨v3, hv3, hb6⟩ := (bind_eq_ok _ _ _).mp hb6
                  have e := Result.ok_injective hb6
                  simp only [Prod.mk.injEq] at e
                  obtain ⟨-, rfl⟩ := e
                  have e7 : i7 = UScalar.cast .U32 src := by simpa [lift] using hi7.symm
                  subst e7
                  split at hinf
                  · rename_i hge
                    obtain ⟨i8, hi8, hinf1⟩ := (bind_eq_ok _ _ _).mp hinf
                    obtain ⟨i9, hi9, hinf2⟩ := (bind_eq_ok _ _ _).mp hinf1
                    split at hinf2
                    rotate_left
                    · simp at hinf2
                    rename_i hle9
                    have hle : i9.val ≤ frame.val := by simpa using hle9
                    obtain ⟨i10, hi10, hinf3⟩ := (bind_eq_ok _ _ _).mp hinf2
                    obtain ⟨i11, hi11, hinf4⟩ := (bind_eq_ok _ _ _).mp hinf3
                    have h11 : i11 = 0#i64 := by simpa using hinf4
                    have e8 : i8 = IScalar.cast .I64 off := by simpa [lift] using hi8.symm
                    have e10 : i10 = IScalar.cast .I64 off := by simpa [lift] using hi10.symm
                    subst e8 e10 h11
                    have hmod8 : (IScalar.cast .I64 off).val % 8 = 0 := by
                      have sp := IScalar.rem_spec (IScalar.cast .I64 off) (y := 8#i64) (by decide)
                      rw [hi11, WP.spec_ok] at sp
                      have h8 : (8#i64 : Std.I64).val = 8 := by decide
                      have h0 : (0#i64 : Std.I64).val = 0 := by decide
                      rw [h8, h0] at sp
                      have : (0 : Int) ≤ (IScalar.cast .I64 off).val := by scalar_tac
                      rw [Int.tmod_eq_emod_of_nonneg this] at sp
                      omega
                    have c0 := cast_i64_val' off
                    have a9 := IScalar.add_equiv (IScalar.cast .I64 off) 8#i64
                    rw [hi9] at a9
                    try simp only at a9
                    refine ⟨by simpa using hc, UScalar.eq_of_val_eq (by simpa [bne_iff_ne] using hb), ?_, ?_,
                      Ssa.push_ok _ _ _ hv3,
                      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, e1, by simpa using hmv, rfl, hsp, hctx,
                      by rw [← cast_i64_val' off]; exact hmod8, hheap, hreds, hcsr'⟩
                    · have : (0 : Int) ≤ (IScalar.cast .I64 off).val := by scalar_tac
                      omega
                    · have : i9.val = (IScalar.cast .I64 off).val + 8 := by
                        have := a9.2.1; simpa using this
                      omega
                  · simp at hinf
            · simp at hb6
    | CallRt sym safepoint =>
      obtain ⟨b6, hb6, hm⟩ := (bind_eq_ok _ _ _).mp hm
      obtain ⟨rt, hrt, hm⟩ := (bind_eq_ok _ _ _).mp hm
      obtain ⟨⟨b7, b8, b9, b10, i6⟩, hb7, hm⟩ := (bind_eq_ok _ _ _).mp hm
      have hm := Result.ok_injective hm
      simp only [Prod.mk.injEq] at hm
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hm
      split at hb7
      · simp at hb7
      · rename_i hc
        split at hb7
        · rename_i hrt1
          obtain ⟨b11, hb11, hb7⟩ := (bind_eq_ok _ _ _).mp hb7
          obtain ⟨b12, hb12, hb7⟩ := (bind_eq_ok _ _ _).mp hb7
          have e := Result.ok_injective hb7
          simp only [Prod.mk.injEq] at e
          obtain ⟨-, rfl, rfl, rfl, rfl⟩ := e
          cases b6 with
          | true =>
            simp only [↓reduceIte] at hb12
            cases Result.ok_injective hb12
            exact ⟨by simpa using hc, .inl hb6, rfl, hb11, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, e1, rfl⟩
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at hb12 hrt
            cases Result.ok_injective hb12
            rw [hrt1] at hrt
            rw [hrt] at hb11
            cases Result.ok_injective hb11
            exact ⟨by simpa using hc, .inr hrt, rfl, hrt, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, e1, rfl⟩
        · simp at hb7
    | GrowStack fr =>
      obtain ⟨⟨b6, b7, i6⟩, hb6, hm⟩ := (bind_eq_ok _ _ _).mp hm
      have hm := Result.ok_injective hm
      simp only [Prod.mk.injEq] at hm
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hm
      split at hb6
      · simp at hb6
      · rename_i hc
        split at hb6
        · simp at hb6
        · rename_i hmv
          obtain ⟨b9, hb9, hb6⟩ := (bind_eq_ok _ _ _).mp hb6
          split at hb6
          · rename_i hb9t
            have e := Result.ok_injective hb6
            simp only [Prod.mk.injEq] at e
            obtain ⟨-, rfl, rfl⟩ := e
            exact ⟨by simpa using hc, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, e1, rfl,
              by simpa using hmv, vec_is_empty _ hb9 hb9t⟩
          · simp at hb6
    | Jmp label =>
      obtain ⟨tgt, htgt, hm⟩ := (bind_eq_ok _ _ _).mp hm
      obtain ⟨⟨i6, b6, b7, i7⟩, hj, hm⟩ := (bind_eq_ok _ _ _).mp hm
      have hm := Result.ok_injective hm
      simp only [Prod.mk.injEq] at hm
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hm
      split at hj
      · rename_i hc
        obtain ⟨⟨i8, b8, i9⟩, hh, hj⟩ := (bind_eq_ok _ _ _).mp hj
        have e := Result.ok_injective hj
        simp only [Prod.mk.injEq] at e
        obtain ⟨rfl, rfl, -, rfl⟩ := e
        refine ⟨hc, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
        split at hh
        · have e := Result.ok_injective hh
          simp only [Prod.mk.injEq] at e
          obtain ⟨rfl, rfl, rfl⟩ := e
          exact .inr ⟨e1, rfl, rfl⟩
        · rename_i hhop
          obtain ⟨b9, hb9, hh⟩ := (bind_eq_ok _ _ _).mp hh
          split at hh
          · rename_i hb9t
            obtain ⟨c9, hc9, hh⟩ := (bind_eq_ok _ _ _).mp hh
            split at hh
            · rename_i hcn
              split at hh
              · rename_i htn
                have e := Result.ok_injective hh
                simp only [Prod.mk.injEq] at e
                obtain ⟨rfl, rfl, rfl⟩ := e
                subst hcn
                exact .inl ⟨by simpa using hhop, vec_is_empty _ hb9 hb9t, hc9, tgt, htgt,
                  by simpa [bne_iff_ne] using htn, e1, rfl, rfl⟩
              · have e := Result.ok_injective hh
                simp only [Prod.mk.injEq] at e
                obtain ⟨rfl, rfl, rfl⟩ := e
                exact .inr ⟨e1, rfl, rfl⟩
            · have e := Result.ok_injective hh
              simp only [Prod.mk.injEq] at e
              obtain ⟨rfl, rfl, rfl⟩ := e
              exact .inr ⟨e1, rfl, rfl⟩
          · have e := Result.ok_injective hh
            simp only [Prod.mk.injEq] at e
            obtain ⟨rfl, rfl, rfl⟩ := e
            exact .inr ⟨e1, rfl, rfl⟩
      · simp at hj
    | _ =>
      have hm := Result.ok_injective hm
      simp only [Prod.mk.injEq] at hm
      simp at hm

/-- Every op of the stub scan counts one step. -/
theorem stub_scan_op_steps {p : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {frame : Std.I64} {sc sc' : mach_verify.segprod.StubScan}
    (h : mach_verify.segprod.stub_scan_op p mf frame sc = ok sc') :
    sc'.steps.val = sc.steps.val + 1 := by
  unfold mach_verify.segprod.stub_scan_op at h
  obtain ⟨st, hst, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨⟨_, _, _, _, _, _, _, _, _, _, _, _, _⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  cases Result.ok_injective h
  show st.val = sc.steps.val + 1
  have := UScalar.add_equiv sc.steps 1#u32; rw [hst] at this; simp at this; omega

/-! ## The stub scan, the whole run -/

/-- One accepted step of the stub scan: the scan has not reached its `Jmp back` yet and the op at
`sc.i` is one `ScanOp` allows. -/
def ScanStep (p : mach_verify.segprod.Prod) (mf : BeamcCore.Mach.mach.PhysMachFunction)
    (frame : Std.I64) (sc sc' : mach_verify.segprod.StubScan) : Prop :=
  sc.back = opt_verify.seg.NONE ∧ ∃ op, mf.ops.val[sc.i.val]? = some op ∧ ScanOp p frame op sc sc'

/-- **The stub scan's loop** (`stub_at`'s `while`): when it ends accepting (`ok`), the state it
ends in was reached from the start by accepted steps (`ScanStep`), and the loop's results are that
state's fields. -/
theorem stub_at_loop0_run {p : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {frame : Std.I64} {sc0 : mach_verify.segprod.StubScan}
    {ok1 gc_alloc collects hw : Bool} {words : Std.U64} {sp back : Std.U32}
    {saves loads : alloc.vec.Vec (Std.U32 × Std.I32)}
    (h : mach_verify.segprod.stub_at_loop0 p.ri p.label_pos p.cut_of p.frame p.steps p.ends
      p.resolved p.resolver_pos p.last_callind p.exc_branches mf frame sc0 =
        ok (ok1, gc_alloc, collects, hw, words, sp, back, saves, loads))
    (hok : ok1 = true) :
    ∃ sc, Relation.ReflTransGen (ScanStep p mf frame) sc0 sc ∧ sc.ok = true ∧
      sc.gc_alloc = gc_alloc ∧ sc.collects = collects ∧ sc.has_words = hw ∧ sc.words = words ∧
      sc.sp = sp ∧ sc.back = back ∧ sc.saves = saves ∧ sc.loads = loads := by
  unfold mach_verify.segprod.stub_at_loop0 at h
  refine loop_ind _ (fun x => 64 - x.steps.val)
    (fun x => x.ok = true → Relation.ReflTransGen (ScanStep p mf frame) sc0 x)
    (fun y => y.1 = true → ∃ sc, Relation.ReflTransGen (ScanStep p mf frame) sc0 sc ∧ sc.ok = true ∧
      sc.gc_alloc = y.2.1 ∧ sc.collects = y.2.2.1 ∧ sc.has_words = y.2.2.2.1 ∧
      sc.words = y.2.2.2.2.1 ∧ sc.sp = y.2.2.2.2.2.1 ∧ sc.back = y.2.2.2.2.2.2.1 ∧
      sc.saves = y.2.2.2.2.2.2.2.1 ∧ sc.loads = y.2.2.2.2.2.2.2.2) ?_ _ _
    (fun _ => Relation.ReflTransGen.refl) h hok
  intro x hx
  unfold mach_verify.segprod.stub_at_loop0.body
  simp only [alloc.vec.Vec.len]
  constructor
  · intro y hy
    split at hy <;> (try split at hy) <;> (try split at hy) <;> (try split at hy) <;> first
      | (obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy; simp at hy)
      | (have e := Result.ok_injective hy
         simp only [ControlFlow.done.injEq] at e
         subst e
         intro hy1
         exact ⟨x, hx hy1, hy1, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
  · intro x' hx'
    split at hx'
    · rename_i hxo
      split at hx'
      · rename_i hb
        split at hx'
        · split at hx'
          · rename_i hs
            obtain ⟨sc1, hsc1, hx'⟩ := (bind_eq_ok _ _ _).mp hx'
            have := Result.ok_injective hx'
            simp only [ControlFlow.cont.injEq] at this
            subst this
            have hs' : x.steps.val < 64 := by simpa using hs
            refine ⟨fun hok' => ?_, ?_⟩
            · obtain ⟨-, op, hop, hso⟩ := stub_scan_op_ok hsc1 hok'
              exact Relation.ReflTransGen.tail (hx hxo) ⟨hb, op, hop, hso⟩
            · have := stub_scan_op_steps hsc1
              omega
          · simp at hx'
        · simp at hx'
      · simp at hx'
    · simp at hx'

/-! ## The saves and the restores -/

/-- `PartialEq` on `(u32, i32)` is equality. -/
theorem pair_eq_i32 {p q : Std.U32 × Std.I32} {b : Bool}
    (h : Pair.Insts.CoreCmpPartialEqPair.eq core.cmp.PartialEqU32 core.cmp.PartialEqI32 p q = ok b) :
    b = true → p = q := by
  intro hb
  subst hb
  unfold Pair.Insts.CoreCmpPartialEqPair.eq at h
  obtain ⟨f, hf, h⟩ := (bind_eq_ok _ _ _).mp h
  simp only [core.cmp.PartialEqU32, liftFun2] at hf
  split at h
  · simp only [core.cmp.PartialEqI32, liftFun2] at h
    have e1 := Result.ok_injective hf
    have e2 := Result.ok_injective h
    obtain ⟨p1, p2⟩ := p
    obtain ⟨q1, q2⟩ := q
    simp_all
  · simp at h

/-- `stub_at`'s inner matching loop for save `s`: either it marks one restore `k` not used yet
with the same register and slot (`hit`), or it changes nothing. -/
theorem stub_at_loop2_loop0_spec {saves loads : alloc.vec.Vec (Std.U32 × Std.I32)}
    {used u' : alloc.vec.Vec Bool} {s : Std.Usize} {hit : Bool}
    (h : mach_verify.segprod.stub_at_loop2_loop0 saves loads used s false 0#usize = ok (u', hit)) :
    (hit = true → ∃ k, ∃ hk : k < used.val.length, used.val[k] = false ∧
      loads.val[k]? = saves.val[s.val]? ∧ u'.val = used.val.set k true) ∧
    (hit = false → u' = used) := by
  unfold mach_verify.segprod.stub_at_loop2_loop0 at h
  refine loop_ind _ (fun x => loads.val.length - x.2.2.val)
    (fun x => (x.2.1 = true → ∃ k, ∃ hk : k < used.val.length, used.val[k] = false ∧
      loads.val[k]? = saves.val[s.val]? ∧ x.1.val = used.val.set k true) ∧
      (x.2.1 = false → x.1 = used))
    (fun y => (y.2 = true → ∃ k, ∃ hk : k < used.val.length, used.val[k] = false ∧
      loads.val[k]? = saves.val[s.val]? ∧ y.1.val = used.val.set k true) ∧
      (y.2 = false → y.1 = used)) ?_ _ _ ⟨by simp, fun _ => rfl⟩ h
  rintro ⟨u, ht, t⟩ ⟨h1, h2⟩
  dsimp only at h1 h2 ⊢
  unfold mach_verify.segprod.stub_at_loop2_loop0.body
  simp only [alloc.vec.Vec.len]
  constructor
  · intro y hy
    split at hy
    · obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
      obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
      simp at hy
    · have := Result.ok_injective hy
      simp only [ControlFlow.done.injEq] at this
      subst this
      exact ⟨h1, h2⟩
  · intro x' hx
    split at hx
    · rename_i hlt
      obtain ⟨⟨u1, hit1⟩, hu1, hx⟩ := (bind_eq_ok _ _ _).mp hx
      obtain ⟨t1, ht1, hx⟩ := (bind_eq_ok _ _ _).mp hx
      have := Result.ok_injective hx
      simp only [ControlFlow.cont.injEq] at this
      subst this
      have e1 := add1_ok _ _ ht1
      have hlt' : t.val < loads.val.length := by simpa using hlt
      refine ⟨?_, by simp only; omega⟩
      dsimp only
      split at hu1
      · rename_i hh
        cases Result.ok_injective hu1
        exact ⟨h1, h2⟩
      · rename_i hh
        have hh' : ht = false := by simpa using hh
        have eu := h2 hh'
        subst eu
        obtain ⟨b, hb, hu1⟩ := (bind_eq_ok _ _ _).mp hu1
        obtain ⟨hbl, rfl⟩ := vidx_ok _ _ _ hb
        split at hu1
        · cases Result.ok_injective hu1
          exact ⟨fun e => (hh (by simpa using e)).elim, fun _ => rfl⟩
        · rename_i hbf
          obtain ⟨q, hq, hu1⟩ := (bind_eq_ok _ _ _).mp hu1
          obtain ⟨hql, rfl⟩ := vidx_ok _ _ _ hq
          obtain ⟨q1, hq1, hu1⟩ := (bind_eq_ok _ _ _).mp hu1
          obtain ⟨hq1l, rfl⟩ := vidx_ok _ _ _ hq1
          obtain ⟨b1, hb1, hu1⟩ := (bind_eq_ok _ _ _).mp hu1
          split at hu1
          · rename_i hb1t
            have heq := pair_eq_i32 hb1 hb1t
            obtain ⟨⟨z, back⟩, hz, hu1⟩ := (bind_eq_ok _ _ _).mp hu1
            obtain ⟨hzl, -, hset⟩ := BeamcProofs.CertCheck.SegprodTrace.index_mut_elem hz
            have e := Result.ok_injective hu1
            simp only [Prod.mk.injEq] at e
            obtain ⟨rfl, rfl⟩ := e
            refine ⟨fun _ => ⟨t.val, hzl, by simpa using hbf, ?_, hset true⟩, fun e => by simp at e⟩
            rw [List.getElem?_eq_getElem hql, List.getElem?_eq_getElem hq1l, heq]
          · cases Result.ok_injective hu1
            exact ⟨fun e => (hh (by simpa using e)).elim, fun _ => rfl⟩
    · simp at hx

theorem count_set_true {l : List Bool} {k : Nat} (hk : k < l.length) (hf : l[k] = false) :
    (l.set k true).count true = l.count true + 1 := by
  induction l generalizing k with
  | nil => simp at hk
  | cons a l ih =>
    cases k with
    | zero =>
      simp only [List.getElem_cons_zero] at hf
      subst hf
      simp [List.count_cons]
    | succ k =>
      simp only [List.getElem_cons_succ] at hf
      simp only [List.set_cons_succ, List.count_cons]
      rw [ih (by simpa using hk) hf]
      omega

/-- **`stub_at`'s matching** of the saves against the restores (its second loop, from
`ok1 = true`, no restore used, no register yet): when it accepts, the registers are the saves'
registers in order, every save has a restore with the same register and slot, and (as many
restores as saves) every restore is one of the saves. -/
theorem stub_at_loop2_spec {saves loads : alloc.vec.Vec (Std.U32 × Std.I32)}
    {used : alloc.vec.Vec Bool} {regs : alloc.vec.Vec Std.U32} {ok2 : Bool}
    (hused : used.val = List.replicate loads.val.length false)
    (hlen : saves.val.length = loads.val.length)
    (h : mach_verify.segprod.stub_at_loop2 true saves loads used (alloc.vec.Vec.new _) 0#usize =
      ok (ok2, regs))
    (hok : ok2 = true) :
    regs.val = saves.val.map Prod.fst ∧ (∀ x ∈ saves.val, x ∈ loads.val) ∧
      ∀ y ∈ loads.val, y ∈ saves.val := by
  unfold mach_verify.segprod.stub_at_loop2 at h
  refine loop_ind _ (fun x => saves.val.length - x.2.2.2.val)
    (fun x => x.1 = true → x.2.1.val.length = loads.val.length ∧
      (∀ t (ht : t < loads.val.length), x.2.1.val[t]? = some true → loads.val[t] ∈ saves.val) ∧
      x.2.1.val.count true = x.2.2.2.val ∧
      (∀ k (hk : k < x.2.2.2.val) (hk' : k < saves.val.length), saves.val[k] ∈ loads.val) ∧
      x.2.2.1.val = (saves.val.take x.2.2.2.val).map Prod.fst ∧ x.2.2.2.val ≤ saves.val.length)
    (fun y => y.1 = true → y.2.val = saves.val.map Prod.fst ∧ (∀ x ∈ saves.val, x ∈ loads.val) ∧
      ∀ y ∈ loads.val, y ∈ saves.val) ?_ _ _ ?_ h hok
  · rintro ⟨o, u, rg, si⟩ hI
    dsimp only at hI ⊢
    unfold mach_verify.segprod.stub_at_loop2.body
    simp only [alloc.vec.Vec.len]
    constructor
    · intro y hy
      split at hy
      · split at hy
        · obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
          obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
          obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
          simp at hy
        · have := Result.ok_injective hy
          simp only [ControlFlow.done.injEq] at this
          subst this
          intro e; simp_all
      · rename_i hge
        have := Result.ok_injective hy
        simp only [ControlFlow.done.injEq] at this
        subst this
        intro ho
        obtain ⟨hul, hmark, hcnt, hsv, hrg, hsl⟩ := hI ho
        have hs : si.val = saves.val.length := by
          have : ¬ si.val < saves.val.length := by simpa using hge
          omega
        refine ⟨by rw [hrg, hs, List.take_length], fun x hx => ?_, fun z hz => ?_⟩
        · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx
          exact hsv k (by omega) hk
        · obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem hz
          have hall : ∀ b ∈ u.val, true = b := by
            rw [← List.count_eq_length]; omega
          have htu : t < u.val.length := by omega
          exact hmark t ht (by rw [List.getElem?_eq_getElem htu, ← hall _ (List.getElem_mem _)])
    · intro x' hx
      split at hx
      · rename_i hlt
        split at hx
        · rename_i ho
          obtain ⟨hul, hmark, hcnt, hsv, hrg, hsl⟩ := hI ho
          obtain ⟨⟨u1, hit⟩, hu1, hx⟩ := (bind_eq_ok _ _ _).mp hx
          obtain ⟨⟨ok3, rg1⟩, hr1, hx⟩ := (bind_eq_ok _ _ _).mp hx
          obtain ⟨s1, hs1, hx⟩ := (bind_eq_ok _ _ _).mp hx
          have := Result.ok_injective hx
          simp only [ControlFlow.cont.injEq] at this
          subst this
          have e1 := add1_ok _ _ hs1
          have hlt' : si.val < saves.val.length := by simpa using hlt
          refine ⟨fun ho3 => ?_, by simp only; omega⟩
          dsimp only at ho3 ⊢
          obtain ⟨hy1, -⟩ := stub_at_loop2_loop0_spec hu1
          split at hr1
          · rename_i hh
            obtain ⟨k, hk, hkf, hkl, hku⟩ := hy1 hh
            obtain ⟨⟨r0, o0⟩, hq, hr1⟩ := (bind_eq_ok _ _ _).mp hr1
            obtain ⟨hql, hqe⟩ := vidx_ok _ _ _ hq
            obtain ⟨rg2, hrg2, hr1⟩ := (bind_eq_ok _ _ _).mp hr1
            have e := Result.ok_injective hr1
            simp only [Prod.mk.injEq] at e
            obtain ⟨rfl, rfl⟩ := e
            have hkl' : k < loads.val.length := by omega
            have hsave : loads.val[k] = saves.val[si.val] := by
              have := hkl
              rw [List.getElem?_eq_getElem hkl', List.getElem?_eq_getElem hlt'] at this
              simpa using this
            refine ⟨by rw [hku, List.length_set]; exact hul, fun t ht hm => ?_, ?_, fun j hj hj' => ?_, ?_,
              by omega⟩
            · rw [hku] at hm
              by_cases htk : t = k
              · subst htk
                rw [hsave]; exact List.getElem_mem _
              · rw [List.getElem?_set_ne (Ne.symm htk)] at hm
                exact hmark t ht hm
            · rw [hku, count_set_true hk hkf, hcnt, e1]
            · by_cases hjs : j < si.val
              · exact hsv j hjs hj'
              · have : j = si.val := by omega
                subst this
                rw [← hsave]; exact List.getElem_mem _
            · rw [Ssa.push_ok _ _ _ hrg2, hrg, e1, List.take_succ_eq_append_getElem hlt', List.map_append]
              rw [show saves.val[si.val] = (r0, o0) from hqe.symm]; rfl
          · have e := Result.ok_injective hr1
            simp only [Prod.mk.injEq] at e
            rw [← e.1] at ho3
            simp at ho3
        · simp at hx
      · simp at hx
  · intro _
    refine ⟨by rw [hused]; simp, fun t ht hm => ?_, by rw [hused]; simp [List.count_replicate],
      fun k hk => absurd hk (by simp), by simp, by simp⟩
    simp [hused, List.getElem?_replicate] at hm

/-! ## The save slots apart, and their list -/

/-- `slot_overlaps a b = ok false`: the 8-byte slots at `a` and `b` are apart. -/
theorem slot_overlaps_false {a b : Std.I64} (h : mach_verify.segprod.slot_overlaps a b = ok false) :
    8 ≤ a.val - b.val ∨ 8 ≤ b.val - a.val := by
  unfold mach_verify.segprod.slot_overlaps at h
  obtain ⟨i, hi, h⟩ := (bind_eq_ok _ _ _).mp h
  have ei := IScalar.sub_equiv a b
  rw [hi] at ei
  try simp only at ei
  have hv : i.val = a.val - b.val := ei.2.1
  split at h
  · rename_i hlt
    obtain ⟨i1, hi1, h⟩ := (bind_eq_ok _ _ _).mp h
    have ei1 := IScalar.sub_equiv b a
    rw [hi1] at ei1
    try simp only at ei1
    have hv1 : i1.val = b.val - a.val := ei1.2.1
    have : ¬ i1.val < 8 := by
      intro hc
      have := Result.ok_injective h
      simp only [decide_eq_false_iff_not] at this
      exact this (by scalar_tac)
    right; omega
  · rename_i hge
    left
    have : ¬ i.val < 8 := fun hc => hge (by scalar_tac)
    omega

/-- Two saves are apart: their 8-byte slots do not overlap (`slot_overlaps` is false), and they
save different registers. -/
def PairApart (x y : Std.U32 × Std.I32) : Prop :=
  mach_verify.segprod.slot_overlaps (IScalar.cast .I64 x.2) (IScalar.cast .I64 y.2) = ok false ∧ x.1 ≠ y.1

def SavesApart (saves : alloc.vec.Vec (Std.U32 × Std.I32)) : Prop :=
  ∀ (a b : Nat) (x y : Std.U32 × Std.I32), a < b → saves.val[a]? = some x → saves.val[b]? = some y →
    PairApart x y

/-- `stub_at`'s pairwise loop for save `a` (from `b = a + 1`, accepting): it ends accepting only if
save `a` is apart from every later save. -/
theorem stub_at_loop1_loop0_spec {saves : alloc.vec.Vec (Std.U32 × Std.I32)} {a b : Std.Usize}
    {r : Bool} (h : mach_verify.segprod.stub_at_loop1_loop0 true saves a b = ok r) (hr : r = true) :
    ∀ (b' : Nat) (x y : Std.U32 × Std.I32), b.val ≤ b' → saves.val[a.val]? = some x →
      saves.val[b']? = some y →
      PairApart x y := by
  unfold mach_verify.segprod.stub_at_loop1_loop0 at h
  refine loop_ind _ (fun z => saves.val.length - z.2.val)
    (fun z => z.1 = true → b.val ≤ z.2.val ∧ ∀ (b' : Nat) (x y : Std.U32 × Std.I32), b.val ≤ b' →
      b' < z.2.val → saves.val[a.val]? = some x → saves.val[b']? = some y →
      PairApart x y)
    (fun z => z = true → ∀ (b' : Nat) (x y : Std.U32 × Std.I32), b.val ≤ b' →
      saves.val[a.val]? = some x → saves.val[b']? = some y →
      PairApart x y)
    ?_ _ _ (fun _ => ⟨le_refl _, fun b' x y h1 h2 => absurd h2 (by dsimp only; omega)⟩) h hr
  rintro ⟨o, c⟩ hI
  dsimp only at hI ⊢
  unfold mach_verify.segprod.stub_at_loop1_loop0.body
  simp only [alloc.vec.Vec.len]
  constructor
  · intro y hy
    split at hy
    · obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
      obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
      obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
      obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
      obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
      obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
      obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
      simp at hy
    · rename_i hge
      have := Result.ok_injective hy
      simp only [ControlFlow.done.injEq] at this
      subst this
      intro ho b' x y hb' hx hy'
      obtain ⟨-, hall⟩ := hI ho
      have : b' < saves.val.length := (List.getElem?_eq_some_iff.mp hy').1
      have : ¬ c.val < saves.val.length := by simpa using hge
      exact hall b' x y hb' (by omega) hx hy'
  · intro z' hz
    split at hz
    · rename_i hlt
      have hlt' : c.val < saves.val.length := by simpa using hlt
      obtain ⟨⟨u1, i1⟩, hp, hz⟩ := (bind_eq_ok _ _ _).mp hz
      obtain ⟨i2, hi2, hz⟩ := (bind_eq_ok _ _ _).mp hz
      obtain ⟨⟨u3, i3⟩, hq, hz⟩ := (bind_eq_ok _ _ _).mp hz
      obtain ⟨i4, hi4, hz⟩ := (bind_eq_ok _ _ _).mp hz
      obtain ⟨b1, hb1, hz⟩ := (bind_eq_ok _ _ _).mp hz
      obtain ⟨o2, ho2, hz⟩ := (bind_eq_ok _ _ _).mp hz
      obtain ⟨c1, hc1, hz⟩ := (bind_eq_ok _ _ _).mp hz
      have := Result.ok_injective hz
      simp only [ControlFlow.cont.injEq] at this
      subst this
      have e1 := add1_ok _ _ hc1
      obtain ⟨hpa, hpe⟩ := vidx_ok _ _ _ hp
      obtain ⟨hqa, hqe⟩ := vidx_ok _ _ _ hq
      have e2 : i2 = IScalar.cast .I64 i1 := by simpa [lift] using hi2.symm
      have e4 : i4 = IScalar.cast .I64 i3 := by simpa [lift] using hi4.symm
      subst e2 e4
      refine ⟨fun ho => ?_, by simp only; omega⟩
      dsimp only at ho ⊢
      subst ho
      split at ho2
      · cases Result.ok_injective ho2
      · rename_i hb1f
        split at ho2
        · cases Result.ok_injective ho2
        · rename_i hne
          cases Result.ok_injective ho2
          obtain ⟨hbc, hall⟩ := hI rfl
          refine ⟨by omega, fun b' x y hb' hlt2 hx hy => ?_⟩
          by_cases hbe : b' = c.val
          · subst hbe
            rw [List.getElem?_eq_getElem hpa] at hx
            rw [List.getElem?_eq_getElem hlt'] at hy
            have ex := Option.some.inj hx
            have ey := Option.some.inj hy
            rw [← ex, ← ey, ← hpe, ← hqe]
            refine ⟨?_, hne⟩
            have hbf : b1 = false := by simpa using hb1f
            rw [← hbf]; exact hb1
          · exact hall b' x y hb' (by omega) hx hy
    · simp at hz

/-- `stub_at`'s pairwise loop (from `a = 0`, accepting): when it ends accepting, the saves are
pairwise apart (`SavesApart`). -/
theorem stub_at_loop1_spec {saves : alloc.vec.Vec (Std.U32 × Std.I32)} {r : Bool}
    (h : mach_verify.segprod.stub_at_loop1 true saves 0#usize = ok r) (hr : r = true) :
    SavesApart saves := by
  unfold mach_verify.segprod.stub_at_loop1 at h
  refine loop_ind _ (fun z => saves.val.length - z.2.val)
    (fun z => z.1 = true → ∀ (a b : Nat) (x y : Std.U32 × Std.I32), a < z.2.val → a < b →
      saves.val[a]? = some x → saves.val[b]? = some y →
      PairApart x y)
    (fun z => z = true → SavesApart saves) ?_ _ _
    (fun _ a b x y ha => absurd ha (by simp)) h hr
  rintro ⟨o, c⟩ hI
  dsimp only at hI ⊢
  unfold mach_verify.segprod.stub_at_loop1.body
  simp only [alloc.vec.Vec.len]
  constructor
  · intro y hy
    split at hy
    · split at hy
      · obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
        obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
        obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
        simp at hy
      · have := Result.ok_injective hy
        simp only [ControlFlow.done.injEq] at this
        subst this
        intro e; simp_all
    · rename_i hge
      have := Result.ok_injective hy
      simp only [ControlFlow.done.injEq] at this
      subst this
      intro ho a b x y hab hx hy'
      have : a < saves.val.length := by
        have := (List.getElem?_eq_some_iff.mp hy').1; omega
      have : ¬ c.val < saves.val.length := by simpa using hge
      exact hI ho a b x y (by omega) hab hx hy'
  · intro z' hz
    split at hz
    · rename_i hlt
      split at hz
      · rename_i ho
        obtain ⟨b, hb, hz⟩ := (bind_eq_ok _ _ _).mp hz
        obtain ⟨o2, ho2, hz⟩ := (bind_eq_ok _ _ _).mp hz
        obtain ⟨c1, hc1, hz⟩ := (bind_eq_ok _ _ _).mp hz
        have := Result.ok_injective hz
        simp only [ControlFlow.cont.injEq] at this
        subst this
        have eb := add1_ok _ _ hb
        have ec := add1_ok _ _ hc1
        have hlt' : c.val < saves.val.length := by simpa using hlt
        refine ⟨fun ho2t => ?_, by simp only; omega⟩
        dsimp only at ho2t ⊢
        rw [ho] at ho2
        have hin := stub_at_loop1_loop0_spec ho2 ho2t
        intro a b' x y ha hab hx hy
        by_cases hac : a = c.val
        · subst hac
          exact hin b' x y (by omega) hx hy
        · exact hI ho a b' x y (by omega) hab hx hy
      · simp at hz
    · simp at hz

/-- `stub_at`'s slot list: the saves' slots, in order. -/
theorem stub_at_loop3_spec {saves : alloc.vec.Vec (Std.U32 × Std.I32)} {slots : alloc.vec.Vec Std.I32}
    (h : mach_verify.segprod.stub_at_loop3 saves (alloc.vec.Vec.new _) 0#usize = ok slots) :
    slots.val = saves.val.map Prod.snd := by
  unfold mach_verify.segprod.stub_at_loop3 at h
  refine loop_ind _ (fun x => saves.val.length - x.2.val)
    (fun x => x.1.val = (saves.val.take x.2.val).map Prod.snd ∧ x.2.val ≤ saves.val.length)
    (fun y => y.val = saves.val.map Prod.snd) ?_ _ _ ⟨by simp, by simp⟩ h
  rintro ⟨rs, i⟩ ⟨hr, hi⟩
  dsimp only at hr hi ⊢
  unfold mach_verify.segprod.stub_at_loop3.body
  simp only [alloc.vec.Vec.len]
  constructor
  · intro y hy
    split at hy
    · obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
      obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
      obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
      simp at hy
    · rename_i hn
      have := Result.ok_injective hy
      simp only [ControlFlow.done.injEq] at this
      subst this
      have : i.val = saves.val.length := by
        have : ¬ i.val < saves.val.length := by simpa using hn
        omega
      rw [hr, this, List.take_length]
  · intro x' hx
    split at hx
    · rename_i hlt
      have hlt' : i.val < saves.val.length := by simpa using hlt
      obtain ⟨⟨u, i1⟩, h2, hx⟩ := (bind_eq_ok _ _ _).mp hx
      obtain ⟨_, he⟩ := vidx_ok _ _ _ h2
      obtain ⟨r1, h4, hx⟩ := (bind_eq_ok _ _ _).mp hx
      obtain ⟨i4, h5, hx⟩ := (bind_eq_ok _ _ _).mp hx
      have := Result.ok_injective hx
      simp only [ControlFlow.cont.injEq] at this
      subst this
      have e4 := add1_ok _ _ h5
      refine ⟨⟨?_, by simp only; omega⟩, by simp only; omega⟩
      simp only
      rw [Ssa.push_ok _ _ _ h4, hr, e4, List.take_succ_eq_append_getElem hlt', List.map_append, ← he]
      rfl
    · simp at hx

theorem clone_pairs (v : alloc.vec.Vec (Std.U32 × Std.I32)) :
    alloc.vec.CloneVec.clone (BuiltinClone (Std.U32 × Std.I32)) v = ok v := by
  obtain ⟨slice, copied, same⟩ := (BeamcProofs.Ssa.spec_iff_ok _ _).mp
    (Slice.clone_spec (s := v.slice) (clone := (BuiltinClone (Std.U32 × Std.I32)).clone) (fun _ _ => rfl))
  subst slice
  unfold alloc.vec.CloneVec.clone
  change Std.bind (Slice.clone (BuiltinClone (Std.U32 × Std.I32)).clone v.slice) _ = _
  rw [copied, bind_ok]

theorem resize_new_false {n : Std.Usize} {v : alloc.vec.Vec Bool}
    (ran : alloc.vec.Vec.resize core.clone.CloneBool (alloc.vec.Vec.new Bool) n false = ok v) :
    v.val = List.replicate n.val false := by
  have spec := alloc.vec.Vec.resize_spec core.clone.CloneBool (alloc.vec.Vec.new Bool) n false rfl
  rw [ran] at spec
  simpa [List.resize] using (WP.spec_ok v).mp spec

/-- The stub scan's start at `at + 1`, just after the stub's label. -/
def scan0 (i : Std.Usize) : mach_verify.segprod.StubScan :=
  { i := i, steps := 0#u32, hopped := false, ok := true, called := false, moved := false,
    gc_alloc := false,
    collects := false, has_words := false, words := 0#u64, sp := opt_verify.seg.NONE,
    back := opt_verify.seg.NONE, saves := alloc.vec.Vec.new _, loads := alloc.vec.Vec.new _ }

/-- **T6, the stub `stub_at` finds at label `l`** (`segprod.rs` `stub_at`): `l` has a position
`pos0`; from just after it the scan runs by accepted steps (`ScanStep`, each op one `ScanOp` allows,
in the frame `p.frame` gives) to a state that ends at `Jmp stub.back`; the stub's safepoint, whether
it collects and its registers are that state's (the registers are the saves' registers, in order),
a `GcAlloc` stub's words are the last `MovRI` into the second argument register, every save is
also a restore and every restore also a save (as `(register, slot)` pairs), and there are as many
restores as saves (membership both ways and equal lengths, not a multiset equality); the saves are
pairwise apart (`SavesApart`), and `stub.slots` lists their slots in order. -/
theorem stub_at_full {p : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {l : Std.U32} {stub : mach_verify.segprod.Stub}
    (h : mach_verify.segprod.stub_at p mf l = ok (some stub)) :
    (∃ pos0 : Std.Usize, p.label_pos.val[l.val]? = some pos0 ∧ pos0 ≠ mach_verify.segprod.NOPOS ∧
    ∃ frame : Std.I64, (p.frame = none → frame = 0#i64) ∧
      (∀ f, p.frame = some f → frame = UScalar.hcast .I64 f) ∧
    ∃ i0 sc, pos0 + 1#usize = ok i0 ∧ Relation.ReflTransGen (ScanStep p mf frame) (scan0 i0) sc ∧
      sc.ok = true ∧ sc.back = stub.back ∧ stub.back ≠ opt_verify.seg.NONE ∧ sc.sp = stub.sp ∧
      sc.collects = stub.collects ∧
      stub.alloc_words = (if sc.gc_alloc then (if sc.has_words then some sc.words else none) else none) ∧
      stub.regs.val = sc.saves.val.map Prod.fst ∧ sc.saves.val.length = sc.loads.val.length ∧
      (∀ x ∈ sc.saves.val, x ∈ sc.loads.val) ∧ (∀ y ∈ sc.loads.val, y ∈ sc.saves.val) ∧
      SavesApart sc.saves ∧ stub.slots.val = sc.saves.val.map Prod.snd) ∧ stub.back ≠ l := by
  unfold mach_verify.segprod.stub_at at h
  obtain ⟨i, hi, h⟩ := (bind_eq_ok _ _ _).mp h
  have hiv : i.val = l.val := by
    have := (Result.ok_injective hi).symm
    rw [this]; exact cast_usize_u32 l
  obtain ⟨pos0, hat, h⟩ := (bind_eq_ok _ _ _).mp h
  split at hat
  · rename_i hlt
    obtain ⟨i2, hi2, hat⟩ := (bind_eq_ok _ _ _).mp hat
    have hi2v : i2.val = l.val := by
      have := (Result.ok_injective hi2).symm
      rw [this]; exact cast_usize_u32 l
    obtain ⟨hl2, rfl⟩ := vidx_ok _ _ _ hat
    split at h
    · simp at h
    · rename_i hnp
      obtain ⟨⟨o, frame⟩, hof, h⟩ := (bind_eq_ok _ _ _).mp h
      have hop : o = p.frame ∧ (p.frame = none → frame = 0#i64) ∧
          (∀ f, p.frame = some f → frame = UScalar.hcast .I64 f) := by
        split at hof
        · rename_i hn
          have e := Result.ok_injective hof
          simp only [Prod.mk.injEq] at e
          obtain ⟨rfl, rfl⟩ := e
          exact ⟨hn.symm, fun _ => rfl, fun f hf => by rw [hn] at hf; cases hf⟩
        · rename_i f hf
          obtain ⟨f1, hf1, hof⟩ := (bind_eq_ok _ _ _).mp hof
          have e := Result.ok_injective hof
          simp only [Prod.mk.injEq] at e
          obtain ⟨rfl, rfl⟩ := e
          refine ⟨rfl, fun hn => (by rw [hn] at hf; cases hf), fun g hg => ?_⟩
          rw [hf] at hg; cases hg
          simpa [lift] using hf1.symm
      obtain ⟨rfl, hfn, hfs⟩ := hop
      obtain ⟨i3, hi3, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨⟨ok1, gc_alloc, collects, b, i4, sp, back, v, v1⟩, hl0, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨saves, hsv, h⟩ := (bind_eq_ok _ _ _).mp h
      rw [clone_pairs] at hsv
      cases Result.ok_injective hsv
      obtain ⟨loads, hld, h⟩ := (bind_eq_ok _ _ _).mp h
      rw [clone_pairs] at hld
      cases Result.ok_injective hld
      obtain ⟨words, hw, h⟩ := (bind_eq_ok _ _ _).mp h
      split at h
      · rename_i hok1
        split at h
        · simp at h
        · rename_i hbk
          split at h
          · simp at h
          rename_i hbl
          simp only [alloc.vec.Vec.len] at h
          split at h
          · simp at h
          · rename_i hlen
            have hlen' : v.val.length = v1.val.length := by
              simpa [bne_iff_ne] using hlen
            obtain ⟨okp, hlp, h⟩ := (bind_eq_ok _ _ _).mp h
            by_cases hokp : okp = true
            · simp only [hokp, ↓reduceIte] at h
              rw [hok1] at hlp
              have hap := stub_at_loop1_spec hlp hokp
              obtain ⟨used, hused, h⟩ := (bind_eq_ok _ _ _).mp h
              obtain ⟨⟨ok2, regs⟩, hl1, h⟩ := (bind_eq_ok _ _ _).mp h
              obtain ⟨slots, hsl3, h⟩ := (bind_eq_ok _ _ _).mp h
              have hslots := stub_at_loop3_spec hsl3
              have hu := resize_new_false hused
              by_cases hok2 : ok2 = true
              · simp only [hok2, ↓reduceIte] at h
                try rw [hokp] at hl1
                obtain ⟨hrg, hsl, hls⟩ := stub_at_loop2_spec hu hlen' hl1 hok2
                obtain ⟨sc, hrun, hsok, hga, hco, hhw, hwd, hsp, hbk', hsv', hld'⟩ :=
                  stub_at_loop0_run hl0 hok1
                have common : stub.back = back ∧ stub.sp = sp ∧ stub.collects = collects ∧
                    stub.regs = regs ∧ stub.slots = slots ∧
                    stub.alloc_words = (if gc_alloc then words else none) := by
                  by_cases hg : gc_alloc = true
                  · simp only [hg, ↓reduceIte] at h
                    cases Result.ok_injective h
                    simp [hg]
                  · simp only [hg, Bool.false_eq_true, ↓reduceIte] at h
                    cases Result.ok_injective h
                    simp [hg]
                obtain ⟨eb, esp, eco, erg, esl, eaw⟩ := common
                refine ⟨⟨_, by rw [← hi2v]; exact List.getElem?_eq_getElem hl2, hnp, frame, hfn, hfs, i3, sc, hi3,
                  hrun, hsok, by rw [hbk', eb], by rw [eb]; simpa using hbk, by rw [hsp, esp],
                  by rw [hco, eco], ?_, by rw [erg, hrg, hsv'], by rw [hsv', hld']; exact hlen',
                  by rw [hsv', hld']; exact hsl, by rw [hsv', hld']; exact hls, by rw [hsv']; exact hap,
                  by rw [esl, hslots, hsv']⟩, by rw [eb]; simpa using hbl⟩
                rw [eaw, hga, hhw, hwd]
                split at hw
                · rename_i hb
                  cases Result.ok_injective hw
                  simp [hb]
                · rename_i hb
                  cases Result.ok_injective hw
                  simp [hb]
              · simp [hok2] at h
            · simp [hokp] at h
      · simp at h
  · cases Result.ok_injective hat
    split at h
    · simp at h
    · rename_i hn; exact (hn rfl).elim

/-- `stub_at_full` without the stub's own label. -/
theorem stub_at_spec {p : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {l : Std.U32} {stub : mach_verify.segprod.Stub}
    (h : mach_verify.segprod.stub_at p mf l = ok (some stub)) :
    ∃ pos0 : Std.Usize, p.label_pos.val[l.val]? = some pos0 ∧ pos0 ≠ mach_verify.segprod.NOPOS ∧
    ∃ frame : Std.I64, (p.frame = none → frame = 0#i64) ∧
      (∀ f, p.frame = some f → frame = UScalar.hcast .I64 f) ∧
    ∃ i0 sc, pos0 + 1#usize = ok i0 ∧ Relation.ReflTransGen (ScanStep p mf frame) (scan0 i0) sc ∧
      sc.ok = true ∧ sc.back = stub.back ∧ stub.back ≠ opt_verify.seg.NONE ∧ sc.sp = stub.sp ∧
      sc.collects = stub.collects ∧
      stub.alloc_words = (if sc.gc_alloc then (if sc.has_words then some sc.words else none) else none) ∧
      stub.regs.val = sc.saves.val.map Prod.fst ∧ sc.saves.val.length = sc.loads.val.length ∧
      (∀ x ∈ sc.saves.val, x ∈ sc.loads.val) ∧ (∀ y ∈ sc.loads.val, y ∈ sc.saves.val) ∧
      SavesApart sc.saves ∧ stub.slots.val = sc.saves.val.map Prod.snd :=
  (stub_at_full h).1

/-- **A stub does not jump back to its own label** (`segprod.rs` `stub_at`). -/
theorem stub_at_back_ne {p : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {l : Std.U32} {stub : mach_verify.segprod.Stub}
    (h : mach_verify.segprod.stub_at p mf l = ok (some stub)) : stub.back ≠ l :=
  (stub_at_full h).2

end BeamcProofs.CertCheck.SegprodGcStub

namespace BeamcProofs.CertCheck.SegprodTrace

open BeamcCore.CertCheck

/-- **The propagation block is no cold stub**: the stub scan meets its `Jmp`, `FrameExit` or `Ret` before any runtime call. -/
theorem noStub_of_prop {p : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction} {l : U32} (h : mach_verify.segprod.prop_block p mf l = ok true)
    {o : Option mach_verify.segprod.Stub} (ho : mach_verify.segprod.stub_at p mf l = ok o) : o = none := by
  cases o with
  | none => rfl
  | some stub =>
    exfalso
    obtain ⟨pos0, h0, -, frame, -, -, i0, sc, hi0, run, -, hb, hne, -⟩ :=
      SegprodGcStub.stub_at_spec ho
    obtain ⟨lp, h1, -, a, z, ha, opa, na, opz, tail⟩ := SegprodSound.prop_block_spec h
    rw [h0] at h1
    cases h1
    -- The first contiguous segment from `pos0` ends at a `Jmp`, `FrameExit`, or `Ret`.
    obtain ⟨endPos, hae, shape⟩ : ∃ endPos, a < endPos ∧
        ∀ j, pos0.val < j → j ≤ endPos →
          (j < endPos ∧ ((∃ x, mf.ops.val[j]? = some (.Label x)) ∨ ∃ d v, mf.ops.val[j]? = some (.MovRI d v))) ∨
            (∃ l', mf.ops.val[j]? = some (.Jmp l')) ∨
            (∃ f, mf.ops.val[j]? = some (.FrameExit f)) ∨ mf.ops.val[j]? = some .Ret := by
      have fromSeg : ∀ {b : Nat} {hp : Bool}, SegprodSound.PropSeg p mf a b hp →
          (∃ j l', a < j ∧ mf.ops.val[j]? = some (.Jmp l') ∧ SegprodSound.NCL p mf a j) ∨
          (a < b ∧ SegprodSound.NCL p mf a b) := by
        intro b hp s
        cases hp
        · exact .inr s
        · obtain ⟨j, l', -, h1', -, h3', -, -, -, -, -, n1, -⟩ := s
          exact .inl ⟨j, l', h1', h3', n1⟩
      have mk : ∀ {endPos : Nat}, a < endPos → SegprodSound.NCL p mf a endPos →
          ((∃ l', mf.ops.val[endPos]? = some (.Jmp l')) ∨
            (∃ f, mf.ops.val[endPos]? = some (.FrameExit f)) ∨ mf.ops.val[endPos]? = some .Ret) →
          ∃ e, a < e ∧ ∀ j, pos0.val < j → j ≤ e →
            (j < e ∧ ((∃ x, mf.ops.val[j]? = some (.Label x)) ∨ ∃ d v, mf.ops.val[j]? = some (.MovRI d v))) ∨
              (∃ l', mf.ops.val[j]? = some (.Jmp l')) ∨
              (∃ f, mf.ops.val[j]? = some (.FrameExit f)) ∨ mf.ops.val[j]? = some .Ret := by
        intro endPos hlt n1 hend
        refine ⟨endPos, hlt, fun j h1 h2 => ?_⟩
        rcases Nat.lt_trichotomy j a with h' | rfl | h'
        · obtain ⟨x, hx, -⟩ := na j h1 h'
          exact .inl ⟨by omega, .inl ⟨x, hx⟩⟩
        · exact .inl ⟨hlt, .inr ⟨_, _, opa⟩⟩
        rcases Nat.lt_or_eq_of_le h2 with h3 | rfl
        · obtain ⟨x, hx, -⟩ := n1 j h' h3
          exact .inl ⟨h3, .inl ⟨x, hx⟩⟩
        · exact .inr hend
      rcases tail with ⟨-, hp, s⟩ | ⟨f, b, h1', -, -, -, hfe, s1, -⟩
      · rcases fromSeg s with ⟨j, l', hlt, hjp, n1⟩ | ⟨hlt, n1⟩
        · exact mk hlt n1 (.inl ⟨l', hjp⟩)
        · exact mk hlt n1 (.inr (.inr opz))
      · rcases fromSeg s1 with ⟨j, l', hlt, hjp, n1⟩ | ⟨hlt, n1⟩
        · exact mk hlt n1 (.inl ⟨l', hjp⟩)
        · exact mk hlt n1 (.inr (.inl ⟨f, hfe⟩))
    -- the scan stays in it, before its call
    have inv : sc.back = opt_verify.seg.NONE ∧ sc.called = false ∧ pos0.val < sc.i.val ∧ sc.i.val ≤ endPos := by
      clear hb
      induction run with
      | refl =>
        have := BeamcProofs.Ssa.add1_ok _ _ hi0
        refine ⟨rfl, rfl, ?_, ?_⟩
        · show pos0.val < i0.val
          omega
        · show i0.val ≤ endPos
          omega
      | @tail s1 s2 _ st ih =>
        obtain ⟨hb1, hc1, lo, hi⟩ := ih
        obtain ⟨-, op, hop, hs⟩ := st
        rcases shape _ lo hi with ⟨hlt, ⟨x, hx⟩ | ⟨d, v, hx⟩⟩ | ⟨l', hx⟩ | ⟨f, hx⟩ | hx <;>
          (rw [hop] at hx; cases hx)
        · obtain ⟨-, kp, hi', -⟩ := hs
          exact ⟨kp.back.trans hb1, kp.called.trans hc1, by omega, by omega⟩
        · obtain ⟨-, -, -, -, hc2, -, -, -, hb2, -, -, hi', -⟩ := hs
          exact ⟨hb2.trans hb1, hc2.trans hc1, by omega, by omega⟩
        · exact absurd (hs.1.symm.trans hc1) (by decide)
        · exact hs.elim
        · exact hs.elim
    exact False.elim (hne (hb.symm.trans inv.1))

set_option maxHeartbeats 800000 in
/-- **A handler-call's cold trampoline label is no GC stub** (`MovRI r0, TERM_THE_NON_VALUE; Jmp l_chk`). -/
theorem noStub_of_resolver_handler_call {p : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {pos : Usize} {l : U32} {sb : mach_verify.segprod.Stub}
    (hrh : mach_verify.segprod.resolver_handler_call_at p mf p.resolver_pos = ok true)
    (h2 : 2 ≤ pos.val) (hrp : p.resolver_pos.val = pos.val - 2)
    (hat : mf.ops.val[pos.val]? = some (.Jcc .Eq l))
    (hst : mach_verify.segprod.stub_at p mf l = ok (some sb)) : False := by
  obtain ⟨-, l_rerr, h1, hlr, -, hjcc, -, -, -⟩ := resolver_handler_call_spec hrh
  rw [show p.resolver_pos.val + 2 = pos.val by omega, hat] at hjcc
  cases Option.some.inj hjcc
  obtain ⟨pos0, h0, hnopos, frame, -, -, i0, sc, hi0, run, -, hb, hne, -⟩ :=
    SegprodGcStub.stub_at_spec hst
  have htramp : ∃ d v l_chk,
      mf.ops.val[pos0.val + 1]? = some (.MovRI d v) ∧
      mf.ops.val[pos0.val + 2]? = some (.Jmp l_chk) := by
    unfold mach_verify.segprod.resolver_handler_call_at at hrh
    dsimp only at hrh
    obtain ⟨i, -, hrh⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hrh
    split at hrh; · cases Result.ok_injective hrh
    obtain ⟨_, -, hrh⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hrh
    obtain ⟨mo, -, hrh⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hrh
    obtain ⟨⟨p1, cmp0_ok⟩, hcmp0, hrh⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hrh
    obtain ⟨i3, hi3, hrh⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hrh
    obtain ⟨mo1, hmo1, hrh⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hrh
    obtain ⟨l_rerr', hl_rerr, hrh⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hrh
    obtain ⟨_, -, hrh⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hrh
    obtain ⟨mo2, hmo2, hrh⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hrh
    obtain ⟨⟨p2, call_ok⟩, hcall, hrh⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hrh
    obtain ⟨_, -, hrh⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hrh
    obtain ⟨mo3, _, hrh⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hrh
    obtain ⟨l_chk, _, hrh⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hrh
    obtain ⟨_, -, hrh⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hrh
    obtain ⟨mo4, _, hrh⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hrh
    obtain ⟨⟨p3, cmp1_ok⟩, hcmp1, hrh⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hrh
    obtain ⟨_, -, hrh⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hrh
    obtain ⟨_, -, hrh⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hrh
    obtain ⟨⟨_, tramp_ok⟩, htramp, hrh⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hrh
    obtain ⟨_, -, hrh⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hrh
    obtain ⟨_, -, hrh⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hrh
    obtain ⟨_, -, hrh⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hrh
    split at hrh; swap; · cases Result.ok_injective hrh
    split at hrh; swap; · cases Result.ok_injective hrh
    split at hrh; swap; · cases Result.ok_injective hrh
    split at hrh; swap; · cases Result.ok_injective hrh
    rename_i htrampt
    have hmo1_eq : mo1 = .Jcc .Eq l := by
      rw [alloc.vec.Vec.index_slice_index] at hmo1
      obtain ⟨hlt2, eop2⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ hmo1
      have a := UScalar.add_equiv p.resolver_pos 2#usize
      rw [hi3] at a; simp at a
      have hg : mf.ops.val[p.resolver_pos.val + 2]? = some mo1 := by
        rw [show p.resolver_pos.val + 2 = i3.val by omega]
        change mf.ops.slice.val[i3.val]? = some mo1
        rw [List.getElem?_eq_getElem hlt2, ← eop2]
      rw [show p.resolver_pos.val + 2 = pos.val by omega, hat] at hg
      exact Option.some.inj hg.symm
    have hl_eq : l_rerr' = l := by
      subst hmo1_eq; exact (Result.ok_injective hl_rerr).symm
    rw [hl_eq] at htramp
    have hp1 : p1 = p := by
      cases mo <;> simp only at hcmp0 <;> first | (cases Result.ok_injective hcmp0; rfl) | (
        obtain ⟨_, _, hcmp0⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hcmp0
        cases Result.ok_injective hcmp0; rfl)
    have hp2 : p2 = p1 := by cases mo2 <;> cases Result.ok_injective hcall <;> rfl
    have hp3 : p3 = p2 := by
      cases mo4 <;> simp only at hcmp1 <;> first | (cases Result.ok_injective hcmp1; rfl) | (
        obtain ⟨_, _, hcmp1⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hcmp1
        cases Result.ok_injective hcmp1; rfl)
    have hp3p : p3 = p := hp3.trans (hp2.trans hp1)
    rw [hp3p] at htramp
    have hteq : tramp_ok = true := by simpa using htrampt
    rw [hteq] at htramp
    split at htramp; swap; · cases Result.ok_injective htramp
    split at htramp; swap; · cases Result.ok_injective htramp
    obtain ⟨idx, hidx, htramp⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp htramp
    obtain ⟨⟨r, b'⟩, hrb, htramp⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp htramp
    have hbt : b' = true := by simpa using (Prod.mk.inj (Result.ok_injective htramp)).2
    rw [hbt] at hrb
    split at hrb; swap; · cases Result.ok_injective hrb
    obtain ⟨idx2, hidx2, hrb⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hrb
    obtain ⟨at0, hat0, hrb⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hrb
    have hat0_eq : at0 = pos0 := by
      rw [alloc.vec.Vec.index_slice_index] at hat0
      obtain ⟨hlt, e⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ hat0
      have hi2v : idx2.val = l.val := by
        have := Result.ok_injective hidx2; subst this; simp
      have hg : p.label_pos.val[l.val]? = some at0 := by
        rw [← hi2v]; change p.label_pos.slice.val[idx2.val]? = some at0
        rw [List.getElem?_eq_getElem hlt, ← e]
      exact Option.some.inj (hg.symm.trans h0)
    rw [hat0_eq] at hrb
    split at hrb; swap; · cases Result.ok_injective hrb
    obtain ⟨i10, hi10, hrb⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hrb
    split at hrb; swap; · cases Result.ok_injective hrb
    obtain ⟨i12, hi12, hrb⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hrb
    obtain ⟨mo6, hmo6, hrb⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hrb
    obtain ⟨⟨_, mov_ok⟩, hmov, hrb⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hrb
    obtain ⟨mo7, hmo7, hrb⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hrb
    obtain ⟨jmp_ok, hjmp, hrb⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hrb
    obtain ⟨b1, hb1, hrb⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hrb
    have hb1t : b1 = true := by simpa using (Prod.mk.inj (Result.ok_injective hrb)).2
    rw [hb1t] at hb1
    have hmovt : mov_ok = true := by
      cases mov_ok <;> simp at hb1; rfl
    have hjmpt : jmp_ok = true := by
      cases jmp_ok <;> simp [hmovt] at hb1; rfl
    have hm6 : mf.ops.val[pos0.val + 1]? = some mo6 := by
      rw [alloc.vec.Vec.index_slice_index] at hmo6
      obtain ⟨hlt, e⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ hmo6
      have a := UScalar.add_equiv pos0 1#usize; rw [hi12] at a; simp at a
      rw [show pos0.val + 1 = i12.val by omega]
      change mf.ops.slice.val[i12.val]? = some mo6
      rw [List.getElem?_eq_getElem hlt, ← e]
    have hm7 : mf.ops.val[pos0.val + 2]? = some mo7 := by
      rw [alloc.vec.Vec.index_slice_index] at hmo7
      obtain ⟨hlt, e⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ hmo7
      have a := UScalar.add_equiv pos0 2#usize; rw [hi10] at a; simp at a
      rw [show pos0.val + 2 = i10.val by omega]
      change mf.ops.slice.val[i10.val]? = some mo7
      rw [List.getElem?_eq_getElem hlt, ← e]
    have hmo6_eq : ∃ d v, mo6 = .MovRI d v := by
      cases mo6 <;> simp only at hmov <;> first
        | (cases Result.ok_injective hmov; simp at hmovt)
        | (obtain ⟨_, _, hmov⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hmov
           obtain ⟨_, _, hmov⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hmov
           exact ⟨_, _, rfl⟩)
    have hmo7_eq : ∃ lc, mo7 = .Jmp lc := by
      cases mo7 <;> simp only at hjmp <;> first
        | exact ⟨_, rfl⟩
        | (cases Result.ok_injective hjmp; simp at hjmpt)
    obtain ⟨d, v, rfl⟩ := hmo6_eq
    obtain ⟨lc, rfl⟩ := hmo7_eq
    exact ⟨d, v, lc, hm6, hm7⟩
  obtain ⟨d, v, lc, hm1, hm2⟩ := htramp
  have inv : sc.back = opt_verify.seg.NONE ∧ sc.called = false ∧ pos0.val < sc.i.val ∧ sc.i.val ≤ pos0.val + 2 := by
    clear hb
    induction run with
    | refl =>
      have := BeamcProofs.Ssa.add1_ok _ _ hi0
      exact ⟨rfl, rfl, by show pos0.val < i0.val; omega, by show i0.val ≤ pos0.val + 2; omega⟩
    | @tail s1 s2 _ st ih =>
      obtain ⟨hb1, hc1, lo, hi⟩ := ih
      obtain ⟨-, op, hop, hs⟩ := st
      by_cases h1i : s1.i.val = pos0.val + 1
      · rw [h1i, hm1] at hop; cases hop
        obtain ⟨-, -, -, -, hc2, -, -, -, hb2, -, -, hi', -⟩ := hs
        exact ⟨hb2.trans hb1, hc2.trans hc1, by omega, by omega⟩
      · have h2i : s1.i.val = pos0.val + 2 := by omega
        rw [h2i, hm2] at hop; cases hop
        exact absurd (hs.1.symm.trans hc1) (by decide)
  exact hne (hb.symm.trans inv.1)

/-- **`one_op` on a cold stub's `Jcc` is `jcc`**: a folded arithmetic check's label is the propagation block. -/
theorem one_op_jcc_stub {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {cond : beamc_core.mach.Cond} {l : U32}
    {sb : mach_verify.segprod.Stub} (hst : mach_verify.segprod.stub_at p mf l = ok (some sb))
    (hat : mf.ops.val[pos.val]? = some (.Jcc cond l))
    (ne : r ≠ .Err mach_verify.segprod.ERR_ARITH_CHECK)
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.Jcc cond l) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) :
    mach_verify.segprod.jcc p mf ar pos sp cond l onPath first prev sub = ok (r, p', ar', first', prev', sub') ∧
      sp' = sp ∧ onPath' = onPath := by
  rcases one_op_jcc_split h with ⟨-, -, -, -, -, -, -, -, hr⟩ | ⟨-, -, -, -, -, -, -, h2, hrp, hrh, -⟩ | h
  · rcases past_check_cases hr with ⟨hb, -⟩ | ⟨-, h⟩
    · cases noStub_of_prop hb hst
    · exact absurd h ne
  · obtain ⟨-, l_rerr, -, -, -, hjcc, -, -, -⟩ := resolver_handler_call_spec hrh
    rw [show p.resolver_pos.val + 2 = pos.val by omega, hat] at hjcc
    cases Option.some.inj hjcc
    exact (noStub_of_resolver_handler_call hrh h2 hrp hat hst).elim
  · exact h

end BeamcProofs.CertCheck.SegprodTrace
