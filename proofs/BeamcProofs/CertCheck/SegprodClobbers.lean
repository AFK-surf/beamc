import BeamcProofs.CertCheck.SegprodTrace

/-!
# A call step's clobbers (BAR-NC-KEEP, part A, P4)

`segprod::call_clobbers` (T7 `CallFunc`, T8 packed MFA / resolver rows / `CallInd`, `Send`) writes
`NONE` to every register of the producer's register roles the callee may change
(CALL-CLOBBERS-ALL-CALLER-SAVED, `push_caller_saved_none`): the results, the allocatable GPRs other
than the callee-saved ones (`X86_CSR` = rbx / rbp / r12), the scratch GPRs `s0` / `s1`, the
allocatable FP registers, the FP scratch ones `fs0` / `fs1`, and the pinned `heap` / `reds`. So a
role register that a barrier step built by `call_clobbers` does not write is a callee-saved GPR,
`sp` or `ctx` (`call_clobbers_writes`): exactly the registers the non-collecting row keeps
(`MachEv.RowSat`), which BAR-NC-KEEP (`BarNcRegs.regsOld_nc`'s `keepW`) needs.
-/

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.CertCheck.SegprodClobbers

open BeamcCore.CertCheck
open BeamcProofs.Ssa (bind_eq_ok)
open BeamcProofs.CertCheck.SubstMemo (vec_push_ok)

/-- `r` is in `keep`, or some write of `ws` names it. -/
def Cov (keep : List U32) (ws : List opt_verify.seg.Write) (r : U32) : Prop :=
  r ∈ keep ∨ ∃ w ∈ ws, w.loc = .Reg r

theorem Cov.mono {keep : List U32} {ws ws' : List opt_verify.seg.Write} {r : U32}
    (h : Cov keep ws r) (p : ws <+: ws') : Cov keep ws' r :=
  h.imp id (fun ⟨w, hw, e⟩ => ⟨w, p.subset hw, e⟩)

theorem usz {a b : Usize} (h : a + 1#usize = ok b) : b.val = a.val + 1 := by
  have := UScalar.add_equiv a 1#usize
  rw [h] at this; simp at this; omega

/-! ### `has_u32` and `is_csr` -/

theorem has_u32_body {v : Slice U32} {x : U32} {f : Bool} {i : Usize} {y' : Bool × Usize}
    (inv : f = true → x ∈ v.val)
    (h : mach_verify.segprod.has_u32_loop.body v x f i = ok (cont y')) :
    y'.1 = true → x ∈ v.val := by
  unfold mach_verify.segprod.has_u32_loop.body at h
  by_cases hc : i < Slice.len v
  · rw [if_pos hc] at h
    obtain ⟨i2, hi2, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨f1, hf1, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨i3, -, h⟩ := (bind_eq_ok _ _ _).mp h
    have e := Result.ok_injective h
    simp only [ControlFlow.cont.injEq] at e
    subst e
    intro ht
    by_cases hx : i2 = x
    · obtain ⟨hlt, he⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ hi2
      rw [← hx, he]
      exact List.getElem_mem hlt
    · rw [if_neg hx] at hf1
      cases Result.ok_injective hf1
      exact inv ht
  · rw [if_neg hc] at h
    cases Result.ok_injective h

theorem has_u32_done {v : Slice U32} {x : U32} {f : Bool} {i : Usize} {b : Bool}
    (inv : f = true → x ∈ v.val)
    (h : mach_verify.segprod.has_u32_loop.body v x f i = ok (done b)) :
    b = true → x ∈ v.val := by
  unfold mach_verify.segprod.has_u32_loop.body at h
  by_cases hc : i < Slice.len v
  · rw [if_pos hc] at h
    obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
    cases Result.ok_injective h
  · rw [if_neg hc] at h
    have e := Result.ok_injective h
    simp only [ControlFlow.done.injEq] at e
    subst e
    exact inv

/-- **`has_u32` finds only members.** -/
theorem has_u32_true {v : Slice U32} {x : U32} {b : Bool}
    (h : mach_verify.segprod.has_u32 v x = ok b) : b = true → x ∈ v.val := by
  unfold mach_verify.segprod.has_u32 mach_verify.segprod.has_u32_loop at h
  refine BeamcProofs.Opt.Escape.loop_success
    (fun (y : Bool × Usize) => mach_verify.segprod.has_u32_loop.body v x y.1 y.2)
    (fun y => y.1 = true → x ∈ v.val) (fun b => b = true → x ∈ v.val) ?_ ?_ (false, 0#usize) b
    (fun hf => by cases hf) h
  · intro y y' hy hb
    exact has_u32_body hy hb
  · intro y b' hy hb
    exact has_u32_done hy hb

/-- The callee-saved GPRs of x86-64 (`mach::X86_CSR`: rbx, rbp, r12). -/
def CsrX86 (r : U32) : Prop := r.val = 3 ∨ r.val = 5 ∨ r.val = 12

theorem x86csr_mem {i : Usize} {x : U8} (h : Array.index_usize mach.X86_CSR i = ok x) :
    x.val = 3 ∨ x.val = 5 ∨ x.val = 12 := by
  unfold Array.index_usize at h
  split at h
  · simp at h
  · rename_i y hy
    have e := Result.ok_injective h
    subst e
    rw [Array.getElem?_Usize_eq] at hy
    have hm := List.mem_of_getElem? hy
    simp [mach.X86_CSR, Array.make] at hm
    rcases hm with rfl | rfl | rfl <;> simp

theorem is_csr_body {r : U32} {f : Bool} {i : Usize} {y' : Bool × Usize}
    (inv : f = true → CsrX86 r)
    (h : mach_verify.segprod.is_csr_loop.body r f i = ok (cont y')) : y'.1 = true → CsrX86 r := by
  unfold mach_verify.segprod.is_csr_loop.body at h
  obtain ⟨s, -, h⟩ := (bind_eq_ok _ _ _).mp h
  by_cases hc : i < Slice.len s
  · rw [if_pos hc] at h
    obtain ⟨i2, hi2, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨i3, hi3, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨f1, hf1, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨i4, -, h⟩ := (bind_eq_ok _ _ _).mp h
    have e := Result.ok_injective h
    simp only [ControlFlow.cont.injEq] at e
    subst e
    intro ht
    by_cases hx : i3 = r
    · have e3 : UScalar.cast .U32 i2 = i3 := Result.ok_injective hi3
      have hv : r.val = i2.val := by rw [← hx, ← e3]; simp
      unfold CsrX86
      rw [hv]
      exact x86csr_mem hi2
    · rw [if_neg hx] at hf1
      cases Result.ok_injective hf1
      exact inv ht
  · rw [if_neg hc] at h
    cases Result.ok_injective h

theorem is_csr_done {r : U32} {f : Bool} {i : Usize} {b : Bool}
    (inv : f = true → CsrX86 r)
    (h : mach_verify.segprod.is_csr_loop.body r f i = ok (done b)) : b = true → CsrX86 r := by
  unfold mach_verify.segprod.is_csr_loop.body at h
  obtain ⟨s, -, h⟩ := (bind_eq_ok _ _ _).mp h
  by_cases hc : i < Slice.len s
  · rw [if_pos hc] at h
    obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
    cases Result.ok_injective h
  · rw [if_neg hc] at h
    have e := Result.ok_injective h
    simp only [ControlFlow.done.injEq] at e
    subst e
    exact inv

/-- **`is_csr` holds only of x86-64's callee-saved GPRs.** -/
theorem is_csr_true {r : U32} {b : Bool} (h : mach_verify.segprod.is_csr r = ok b) :
    b = true → CsrX86 r := by
  unfold mach_verify.segprod.is_csr mach_verify.segprod.is_csr_loop at h
  refine BeamcProofs.Opt.Escape.loop_success
    (fun (y : Bool × Usize) => mach_verify.segprod.is_csr_loop.body r y.1 y.2)
    (fun y => y.1 = true → CsrX86 r) (fun b => b = true → CsrX86 r) ?_ ?_ (false, 0#usize) b
    (fun hf => by cases hf) h
  · intro y y' hy hb
    exact is_csr_body hy hb
  · intro y b' hy hb
    exact is_csr_done hy hb

/-! ### `push_caller_saved_none` -/

/-- One push unless kept: the register is covered, the old writes a prefix. -/
theorem push_unless {keep : Slice U32} {r : U32} {ws ws' : alloc.vec.Vec opt_verify.seg.Write}
    {b : Bool} (hb : mach_verify.segprod.has_u32 keep r = ok b)
    (h : (if b = true then ok ws else alloc.vec.Vec.push ws
      ({ loc := (opt_verify.seg.Loc.Reg r), val := opt_verify.seg.NONE } : opt_verify.seg.Write)) =
      ok ws') :
    ws.val <+: ws'.val ∧ Cov keep.val ws'.val r := by
  by_cases hk : b = true
  · rw [if_pos hk] at h
    cases Result.ok_injective h
    exact ⟨List.prefix_refl _, .inl (has_u32_true hb hk)⟩
  · rw [if_neg hk] at h
    rw [vec_push_ok h]
    exact ⟨List.prefix_append _ _, .inr ⟨_, List.mem_append_right _ (List.mem_singleton_self _), rfl⟩⟩

/-- `push_caller_saved_none`'s first loop's invariant at `j`: the pool's first `j` registers that
are not callee-saved are covered. -/
def PoolUpTo (p : mach_verify.segprod.Prod) (keep : List U32) (ws0 ws : List opt_verify.seg.Write)
    (j : Nat) : Prop :=
  ws0 <+: ws ∧ ∀ k (x : U8), k < j → p.ri.pool.val[k]? = some x →
    ¬ CsrX86 (UScalar.cast .U32 x) → Cov keep ws (UScalar.cast .U32 x)

set_option maxHeartbeats 1000000 in
theorem pool_body {p : mach_verify.segprod.Prod} {keep : Slice U32}
    {ws0 : List opt_verify.seg.Write} {ws : alloc.vec.Vec opt_verify.seg.Write} {j : Usize}
    {y' : alloc.vec.Vec opt_verify.seg.Write × Usize}
    (inv : PoolUpTo p keep.val ws0 ws.val j.val)
    (h : mach_verify.segprod.push_caller_saved_none_loop0.body p keep ws j = ok (cont y')) :
    PoolUpTo p keep.val ws0 y'.1.val y'.2.val := by
  obtain ⟨pre, cov⟩ := inv
  unfold mach_verify.segprod.push_caller_saved_none_loop0.body at h
  by_cases hc : j < alloc.vec.Vec.len p.ri.pool
  · rw [if_pos hc] at h
    obtain ⟨i1, hi1, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨hlt, rfl⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hi1
    obtain ⟨r, hr, h⟩ := (bind_eq_ok _ _ _).mp h
    have er : UScalar.cast .U32 p.ri.pool.val[j.val] = r := Result.ok_injective hr
    subst er
    obtain ⟨b, hb, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨ws1, hws1, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨j1, hj1, h⟩ := (bind_eq_ok _ _ _).mp h
    have e := Result.ok_injective h
    simp only [ControlFlow.cont.injEq] at e
    subst e
    have hj1v := usz hj1
    -- the new register: kept by `is_csr`, or covered by `push_unless`
    have step : ws.val <+: ws1.val ∧
        (¬ CsrX86 (UScalar.cast .U32 p.ri.pool.val[j.val]) →
          Cov keep.val ws1.val (UScalar.cast .U32 p.ri.pool.val[j.val])) := by
      by_cases hbc : b = true
      · rw [if_pos hbc] at hws1
        cases Result.ok_injective hws1
        exact ⟨List.prefix_refl _, fun hn => absurd (is_csr_true hb hbc) hn⟩
      · rw [if_neg hbc] at hws1
        obtain ⟨b1, hb1, hws1⟩ := (bind_eq_ok _ _ _).mp hws1
        obtain ⟨p1, c1⟩ := push_unless hb1 hws1
        exact ⟨p1, fun _ => c1⟩
    obtain ⟨p1, c1⟩ := step
    refine ⟨pre.trans p1, fun k x hk hx hn => ?_⟩
    show Cov keep.val ws1.val (UScalar.cast .U32 x)
    rw [hj1v] at hk
    by_cases hkj : k < j.val
    · exact (cov k x hkj hx hn).mono p1
    · have hk' : k = j.val := by omega
      subst hk'
      rw [List.getElem?_eq_getElem hlt] at hx
      cases Option.some.inj hx
      exact c1 hn
  · rw [if_neg hc] at h
    cases Result.ok_injective h

theorem pool_done {p : mach_verify.segprod.Prod} {keep : Slice U32}
    {ws0 : List opt_verify.seg.Write} {ws : alloc.vec.Vec opt_verify.seg.Write} {j : Usize}
    {y : alloc.vec.Vec U8 × U8 × U8 × U8 × U8 × U8 × U8 × alloc.vec.Vec opt_verify.seg.Write}
    (inv : PoolUpTo p keep.val ws0 ws.val j.val)
    (h : mach_verify.segprod.push_caller_saved_none_loop0.body p keep ws j = ok (done y)) :
    y = (p.ri.falloc, p.ri.s0, p.ri.s1, p.ri.reds, p.ri.heap, p.ri.fs0, p.ri.fs1, ws) ∧
      PoolUpTo p keep.val ws0 ws.val p.ri.pool.val.length := by
  unfold mach_verify.segprod.push_caller_saved_none_loop0.body at h
  by_cases hc : j < alloc.vec.Vec.len p.ri.pool
  · rw [if_pos hc] at h
    obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
    cases Result.ok_injective h
  · rw [if_neg hc] at h
    have e := Result.ok_injective h
    simp only [ControlFlow.done.injEq] at e
    refine ⟨e.symm, inv.1, fun k x hk hx hn => inv.2 k x ?_ hx hn⟩
    have : (alloc.vec.Vec.len p.ri.pool).val = p.ri.pool.val.length := by simp
    have := (show ¬ j.val < (alloc.vec.Vec.len p.ri.pool).val from hc)
    omega

/-- **The pool loop** covers every non-callee-saved register of the pool. -/
theorem pool_loop {p : mach_verify.segprod.Prod} {keep : Slice U32}
    {ws : alloc.vec.Vec opt_verify.seg.Write}
    {y : alloc.vec.Vec U8 × U8 × U8 × U8 × U8 × U8 × U8 × alloc.vec.Vec opt_verify.seg.Write}
    (h : mach_verify.segprod.push_caller_saved_none_loop0 p ws keep 0#usize = ok y) :
    y = (p.ri.falloc, p.ri.s0, p.ri.s1, p.ri.reds, p.ri.heap, p.ri.fs0, p.ri.fs1, y.2.2.2.2.2.2.2) ∧
      PoolUpTo p keep.val ws.val y.2.2.2.2.2.2.2.val p.ri.pool.val.length := by
  unfold mach_verify.segprod.push_caller_saved_none_loop0 at h
  refine BeamcProofs.Opt.Escape.loop_success
    (fun (x : alloc.vec.Vec opt_verify.seg.Write × Usize) =>
      mach_verify.segprod.push_caller_saved_none_loop0.body p keep x.1 x.2)
    (fun x => PoolUpTo p keep.val ws.val x.1.val x.2.val)
    (fun y => y = (p.ri.falloc, p.ri.s0, p.ri.s1, p.ri.reds, p.ri.heap, p.ri.fs0, p.ri.fs1,
      y.2.2.2.2.2.2.2) ∧ PoolUpTo p keep.val ws.val y.2.2.2.2.2.2.2.val p.ri.pool.val.length)
    ?_ ?_ (ws, 0#usize) y ⟨List.prefix_refl _, fun k x hk => absurd hk (by simp)⟩ h
  · intro x x' hx hb
    exact pool_body hx hb
  · intro x y hx hb
    obtain ⟨rfl, hp⟩ := pool_done hx hb
    exact ⟨rfl, hp⟩

/-- `push_caller_saved_none`'s second loop (the allocatable FP registers) covers each. -/
def FUpTo (v : alloc.vec.Vec U8) (keep : List U32) (ws0 ws : List opt_verify.seg.Write) (k : Nat) :
    Prop :=
  ws0 <+: ws ∧ ∀ i (x : U8), i < k → v.val[i]? = some x → Cov keep ws (UScalar.cast .U32 x)

set_option maxHeartbeats 1000000 in
theorem f_body {v : alloc.vec.Vec U8} {keep : Slice U32}
    {ws0 : List opt_verify.seg.Write} {ws : alloc.vec.Vec opt_verify.seg.Write} {k : Usize}
    {y' : alloc.vec.Vec opt_verify.seg.Write × Usize}
    (inv : FUpTo v keep.val ws0 ws.val k.val)
    (h : mach_verify.segprod.push_caller_saved_none_loop1.body v keep ws k = ok (cont y')) :
    FUpTo v keep.val ws0 y'.1.val y'.2.val := by
  obtain ⟨pre, cov⟩ := inv
  unfold mach_verify.segprod.push_caller_saved_none_loop1.body at h
  by_cases hc : k < alloc.vec.Vec.len v
  · rw [if_pos hc] at h
    obtain ⟨i1, hi1, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨hlt, rfl⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hi1
    obtain ⟨r, hr, h⟩ := (bind_eq_ok _ _ _).mp h
    have er : UScalar.cast .U32 v.val[k.val] = r := Result.ok_injective hr
    subst er
    obtain ⟨b, hb, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨ws1, hws1, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨k1, hk1, h⟩ := (bind_eq_ok _ _ _).mp h
    have e := Result.ok_injective h
    simp only [ControlFlow.cont.injEq] at e
    subst e
    have hk1v := usz hk1
    obtain ⟨p1, c1⟩ := push_unless hb hws1
    refine ⟨pre.trans p1, fun i x hi hx => ?_⟩
    show Cov keep.val ws1.val (UScalar.cast .U32 x)
    rw [hk1v] at hi
    by_cases hik : i < k.val
    · exact (cov i x hik hx).mono p1
    · have hi' : i = k.val := by omega
      subst hi'
      rw [List.getElem?_eq_getElem hlt] at hx
      cases Option.some.inj hx
      exact c1
  · rw [if_neg hc] at h
    cases Result.ok_injective h

theorem f_done {v : alloc.vec.Vec U8} {keep : Slice U32}
    {ws0 : List opt_verify.seg.Write} {ws : alloc.vec.Vec opt_verify.seg.Write} {k : Usize}
    {y : alloc.vec.Vec opt_verify.seg.Write}
    (inv : FUpTo v keep.val ws0 ws.val k.val)
    (h : mach_verify.segprod.push_caller_saved_none_loop1.body v keep ws k = ok (done y)) :
    FUpTo v keep.val ws0 y.val v.val.length := by
  unfold mach_verify.segprod.push_caller_saved_none_loop1.body at h
  by_cases hc : k < alloc.vec.Vec.len v
  · rw [if_pos hc] at h
    obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
    cases Result.ok_injective h
  · rw [if_neg hc] at h
    have e := Result.ok_injective h
    simp only [ControlFlow.done.injEq] at e
    subst e
    refine ⟨inv.1, fun i x hi hx => inv.2 i x ?_ hx⟩
    have : (alloc.vec.Vec.len v).val = v.val.length := by simp
    have := (show ¬ k.val < (alloc.vec.Vec.len v).val from hc)
    omega

theorem f_loop {v : alloc.vec.Vec U8} {keep : Slice U32}
    {ws y : alloc.vec.Vec opt_verify.seg.Write}
    (h : mach_verify.segprod.push_caller_saved_none_loop1 v ws keep 0#usize = ok y) :
    FUpTo v keep.val ws.val y.val v.val.length := by
  unfold mach_verify.segprod.push_caller_saved_none_loop1 at h
  refine BeamcProofs.Opt.Escape.loop_success
    (fun (x : alloc.vec.Vec opt_verify.seg.Write × Usize) =>
      mach_verify.segprod.push_caller_saved_none_loop1.body v keep x.1 x.2)
    (fun x => FUpTo v keep.val ws.val x.1.val x.2.val)
    (fun y => FUpTo v keep.val ws.val y.val v.val.length)
    ?_ ?_ (ws, 0#usize) y ⟨List.prefix_refl _, fun i x hi => absurd hi (by simp)⟩ h
  · intro x x' hx hb
    exact f_body hx hb
  · intro x y hx hb
    exact f_done hx hb

/-- **The registers `push_caller_saved_none` covers** (`keep` or a write): the pool's
non-callee-saved registers, `s0` / `s1`, the allocatable FP registers, `fs0` / `fs1`, and, unless
`pinned_kept`, `heap` / `reds`. -/
structure Covers (p : mach_verify.segprod.Prod) (keep : List U32) (pk : Bool)
    (ws : List opt_verify.seg.Write) : Prop where
  pool : ∀ x ∈ p.ri.pool.val, ¬ CsrX86 (UScalar.cast .U32 x) → Cov keep ws (UScalar.cast .U32 x)
  s0 : Cov keep ws (UScalar.cast .U32 p.ri.s0)
  s1 : Cov keep ws (UScalar.cast .U32 p.ri.s1)
  falloc : ∀ x ∈ p.ri.falloc.val, Cov keep ws (UScalar.cast .U32 x)
  fs0 : Cov keep ws (UScalar.cast .U32 p.ri.fs0)
  fs1 : Cov keep ws (UScalar.cast .U32 p.ri.fs1)
  heap : pk = false → Cov keep ws (UScalar.cast .U32 p.ri.heap)
  reds : pk = false → Cov keep ws (UScalar.cast .U32 p.ri.reds)

theorem Covers.mono {p : mach_verify.segprod.Prod} {keep : List U32} {pk : Bool}
    {ws ws' : List opt_verify.seg.Write} (h : Covers p keep pk ws) (q : ws <+: ws') :
    Covers p keep pk ws' :=
  ⟨fun x hx hn => (h.pool x hx hn).mono q, h.s0.mono q, h.s1.mono q,
    fun x hx => (h.falloc x hx).mono q, h.fs0.mono q, h.fs1.mono q,
    fun hp => (h.heap hp).mono q, fun hp => (h.reds hp).mono q⟩

theorem mem_idx {α : Type} {l : List α} {x : α} (h : x ∈ l) : ∃ k : Nat, l[k]? = some x := by
  obtain ⟨k, hk, e⟩ := List.getElem_of_mem h
  exact ⟨k, by rw [List.getElem?_eq_getElem hk, e]⟩

set_option maxHeartbeats 2000000 in
/-- **`push_caller_saved_none` covers the callee-may-change role registers.** -/
theorem push_caller_saved_none_covers {p : mach_verify.segprod.Prod}
    {ws ws' : alloc.vec.Vec opt_verify.seg.Write} {keep : Slice U32} {pk : Bool}
    (h : mach_verify.segprod.push_caller_saved_none p ws keep pk = ok ws') :
    ws.val <+: ws'.val ∧ Covers p keep.val pk ws'.val := by
  unfold mach_verify.segprod.push_caller_saved_none at h
  obtain ⟨y, hy, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨ey, ⟨pre0, cov0⟩⟩ := pool_loop hy
  obtain ⟨v, i, i1, i2, i3, i4, i5, ws1⟩ := y
  simp only [Prod.mk.injEq] at ey
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, -⟩ := ey
  simp only [SegprodTrace.uncurry_eq] at h
  try dsimp only at h
  obtain ⟨s0, hs0, h⟩ := (bind_eq_ok _ _ _).mp h
  cases Result.ok_injective hs0
  obtain ⟨b, hb, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨ws2, hws2, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨p2, c2⟩ := push_unless hb hws2
  obtain ⟨s1, hs1, h⟩ := (bind_eq_ok _ _ _).mp h
  cases Result.ok_injective hs1
  obtain ⟨b1, hb1, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨ws3, hws3, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨p3, c3⟩ := push_unless hb1 hws3
  obtain ⟨ws4, hws4, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨p4, c4⟩ := f_loop hws4
  obtain ⟨f0, hf0, h⟩ := (bind_eq_ok _ _ _).mp h
  cases Result.ok_injective hf0
  obtain ⟨b2, hb2, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨ws5, hws5, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨p5, c5⟩ := push_unless hb2 hws5
  obtain ⟨f1, hf1, h⟩ := (bind_eq_ok _ _ _).mp h
  cases Result.ok_injective hf1
  obtain ⟨b3, hb3, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨ws6, hws6, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨p6, c6⟩ := push_unless hb3 hws6
  -- up to `ws6`
  have q26 : ws2.val <+: ws6.val := (p3.trans p4).trans (p5.trans p6)
  have q36 : ws3.val <+: ws6.val := p4.trans (p5.trans p6)
  have q46 : ws4.val <+: ws6.val := p5.trans p6
  have q16 : ws1.val <+: ws6.val := p2.trans q26
  have base : ∀ x ∈ p.ri.pool.val, ¬ CsrX86 (UScalar.cast .U32 x) →
      Cov keep.val ws6.val (UScalar.cast .U32 x) := fun x hx hn => by
    obtain ⟨k, hk⟩ := mem_idx hx
    exact (cov0 k x (List.getElem?_eq_some_iff.mp hk).1 hk hn).mono q16
  have fa : ∀ x ∈ p.ri.falloc.val, Cov keep.val ws6.val (UScalar.cast .U32 x) := fun x hx => by
    obtain ⟨k, hk⟩ := mem_idx hx
    exact (c4.2 k x (List.getElem?_eq_some_iff.mp hk).1 hk).mono q46
  have pre6 : ws.val <+: ws6.val := pre0.trans q16
  by_cases hpk : pk = true
  · rw [if_pos hpk] at h
    cases Result.ok_injective h
    exact ⟨pre6, base, c2.mono q26, c3.mono q36, fa, c5.mono p6, c6,
      (fun hf => by subst hpk; cases hf), (fun hf => by subst hpk; cases hf)⟩
  · rw [if_neg hpk] at h
    obtain ⟨i6, hi6, h⟩ := (bind_eq_ok _ _ _).mp h
    cases Result.ok_injective hi6
    obtain ⟨ws7, hws7, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨i7, hi7, h⟩ := (bind_eq_ok _ _ _).mp h
    cases Result.ok_injective hi7
    have e7 := vec_push_ok hws7
    have e8 := vec_push_ok h
    have q7 : ws6.val <+: ws7.val := by rw [e7]; exact List.prefix_append _ _
    have q8 : ws7.val <+: ws'.val := by rw [e8]; exact List.prefix_append _ _
    have q68 := q7.trans q8
    refine ⟨pre6.trans q68, fun x hx hn => (base x hx hn).mono q68, (c2.mono q26).mono q68,
      (c3.mono q36).mono q68, fun x hx => (fa x hx).mono q68, ((c5.mono p6)).mono q68,
      c6.mono q68,
      fun _ => .inr ⟨{ loc := .Reg (UScalar.cast .U32 p.ri.heap), val := opt_verify.seg.NONE }, ?_, rfl⟩,
      fun _ => .inr ⟨{ loc := .Reg (UScalar.cast .U32 p.ri.reds), val := opt_verify.seg.NONE }, ?_, rfl⟩⟩
    · exact q8.subset (by rw [e7]; exact List.mem_append_right _ (List.mem_singleton_self _))
    · rw [e8]; exact List.mem_append_right _ (List.mem_singleton_self _)

end BeamcProofs.CertCheck.SegprodClobbers
