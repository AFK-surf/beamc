import BeamcProofs.RouteB.E2.Barrier

/-!
# E2 producer, `push_rt_clobbers`: the Float step is followed by the call's `Gc` step (RT-STUB-FLOAT-GC-PAIR)

`segprod::push_rt_clobbers` pushes a `Float` step that writes neither `heap` nor `reds`; that is
sound only because the `Gc` step of the same call comes next (`apply_gc` rebinds every non-CSR
register that is not a root). `push_rt_clobbers` is called at three places in the producer:

* `one_op` on `GrowStack`, and on `CallRt Yield` / `CallRt GcAlloc` (`one_op_growStack_pair`,
  `one_op_yield_pair`, `one_op_gcAlloc_pair`): the op's result is `Op.Step (Gc ..) []`, and the
  Float step is the producer's `prev`; `walk`'s loop then runs `push_step` on that `Gc` step and
  `link`s it after `prev`;
* the out-of-line stub in `jcc`: `push_rt_clobbers`, then `push_step` of the `Gc` step, then `link`
  after the Float step, explicitly.

Both are the sequence `float_gc_pair` covers: `push_rt_clobbers` ; `push_step k` ; `link` after the
returned `prev`. Its conclusion: the step at the returned `prev` is a `Float` step whose `next` is
the pushed step, and that step's kind is `k` (the `Gc` step).
-/

open Aeneas Aeneas.Std Result

namespace BeamcProofs.RouteB.E2

open BeamcCore.CertCheck
open BeamcProofs.Ssa (bind_eq_ok)

/-- `push_step` that succeeds had room: the old length is below `MAX_STEPS`. -/
theorem push_step_lt {p : mach_verify.segprod.Prod} {kind ws i p1}
    (h : mach_verify.segprod.push_step p kind ws = ok (.Ok i, p1)) :
    p.steps.val.length < mach_verify.segprod.MAX_STEPS.val := by
  unfold mach_verify.segprod.push_step at h
  simp only [] at h
  split at h
  · simp at h
  · rename_i hlt
    have h2 : (alloc.vec.Vec.len p.steps).val = p.steps.val.length := by
      simp [alloc.vec.Vec.len]
    have : ¬ (alloc.vec.Vec.len p.steps).val ≥ mach_verify.segprod.MAX_STEPS.val := by
      intro hge; exact hlt (by scalar_tac)
    omega

theorem max_steps_lt_none : mach_verify.segprod.MAX_STEPS.val < opt_verify.seg.NONE.val := by
  unfold mach_verify.segprod.MAX_STEPS opt_verify.seg.NONE; decide

/-- `link` with a `prev` that is not `NONE` sets `prev`'s `next` to `i` and keeps its kind. -/
theorem link_next {p : mach_verify.segprod.Prod} {first prev i p1 first1}
    (h : mach_verify.segprod.link p first prev i = ok (p1, first1))
    (hne : prev ≠ opt_verify.seg.NONE) (st : opt_verify.seg.SymStep)
    (hb : p.steps.val[prev.val]? = some st) :
    ∃ st', p1.steps.val[prev.val]? = some st' ∧ st'.kind = st.kind ∧ st'.next = i := by
  unfold mach_verify.segprod.link at h
  obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
  split at h
  · obtain ⟨i1, hi1, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨⟨ss, back⟩, hm, h⟩ := (bind_eq_ok _ _ _).mp h
    cases Result.ok_injective h
    have hi1' : i1 = UScalar.cast .Usize prev := by
      exact (Result.ok_injective hi1).symm
    have hiv : i1.val = prev.val := by
      subst hi1'; simp only [UScalar.cast_val_eq]
      apply Nat.mod_eq_of_lt
      have hp : prev.val < 4294967296 := by scalar_tac
      have hb : 4294967296 ≤ 2 ^ UScalarTy.Usize.numBits := by
        have h32 : (4294967296 : Nat) = 2 ^ 32 := by rfl
        rw [h32]
        apply Nat.pow_le_pow_right (by decide)
        rcases System.Platform.numBits_eq with h | h <;> simp [UScalarTy.numBits, h]
      omega
    obtain ⟨hi, hset⟩ := vec_index_mut_ok hm
    obtain ⟨hi', hss⟩ := vec_index_mut_val hm
    have hss' : ss = p.steps.val[i1.val]'hi' := hss
    have hset' := hset { ss with next := i }
    simp only at hset'
    show ∃ st', (back { ss with next := i }).val[prev.val]? = some st' ∧ _ ∧ _
    rw [hset', ← hiv]
    rw [← hiv, List.getElem?_eq_getElem hi] at hb
    cases Option.some.inj hb
    exact ⟨{ ss with next := i }, by simp [hi], by rw [hss'], rfl⟩
  · rename_i hc
    apply absurd _ hne
    have h' : prev.val = opt_verify.seg.NONE.val := by simpa using hc
    exact UScalar.eq_of_val_eq h'

/-- `push_rt_clobbers` that succeeds appends one `Float` step and returns its index as the new
`prev` (`link` keeps its kind): the index is the old length. -/
theorem push_rt_clobbers_ok {p : mach_verify.segprod.Prod} {first prev keep p1 first1 prev1}
    (h : mach_verify.segprod.push_rt_clobbers p first prev keep = ok (.Ok (), p1, first1, prev1)) :
    prev1.val = p.steps.val.length ∧ prev1 ≠ opt_verify.seg.NONE ∧
      ∃ st, p1.steps.val[prev1.val]? = some st ∧ st.kind = .Float := by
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
    obtain ⟨hst, hv, -, -⟩ := push_step_ok hps
    have hlt := push_step_lt hps
    refine ⟨hv, ?_, ?_⟩
    · intro e
      have he := congrArg (fun x : Std.U32 => x.val) e
      have := max_steps_lt_none
      omega
    · obtain ⟨st', h1, h2⟩ := link_kind hl p.steps.val.length
          ⟨.Float, ws1, opt_verify.seg.NONE, opt_verify.seg.NONE, opt_verify.seg.NONE⟩
          (by rw [hst]; simp)
      exact ⟨st', by rw [hv]; exact h1, h2⟩
  · dsimp only at h
    obtain ⟨r1, hr, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨c', rfl⟩ := residual_err hr
    simp at h

/-- **RT-STUB-FLOAT-GC-PAIR, the producer sequence**: `push_rt_clobbers`, then `push_step` of a
step of kind `k`, then `link` of that step after the returned `prev` (both `walk`'s loop after
`one_op` returns `Op.Step k ws`, and the stub in `jcc`, explicitly). The step at that `prev` is a
`Float` step whose `next` is the pushed step, and the pushed step has kind `k`. -/
theorem float_gc_pair {p : mach_verify.segprod.Prod} {first prev keep p1 first1 prev1}
    {k ws g p2 p3 first2}
    (h1 : mach_verify.segprod.push_rt_clobbers p first prev keep = ok (.Ok (), p1, first1, prev1))
    (h2 : mach_verify.segprod.push_step p1 k ws = ok (.Ok g, p2))
    (h3 : mach_verify.segprod.link p2 first1 prev1 g = ok (p3, first2)) :
    (∃ st, p3.steps.val[prev1.val]? = some st ∧ st.kind = .Float ∧ st.next = g) ∧
      ∃ sg, p3.steps.val[g.val]? = some sg ∧ sg.kind = k := by
  obtain ⟨hlen, hne, st, hst, hk⟩ := push_rt_clobbers_ok h1
  have hst2 := push_step_prefix h2 _ _ hst
  obtain ⟨st', h1', hk', hn'⟩ := link_next h3 hne _ hst2
  refine ⟨⟨st', h1', by rw [hk', hk], hn'⟩, ?_⟩
  obtain ⟨hs, hg, -, -⟩ := push_step_ok h2
  have hb : p2.steps.val[g.val]? =
      some ⟨k, ws, opt_verify.seg.NONE, opt_verify.seg.NONE, opt_verify.seg.NONE⟩ := by
    rw [hs, hg]; simp
  obtain ⟨sg, hsg, hkg⟩ := link_kind h3 _ _ hb
  exact ⟨sg, hsg, hkg⟩

/-- **`GrowStack`**: `one_op` returns `Op.Step (Gc NONE roots [] 0) []`, and its producer state and
`prev` are those `push_rt_clobbers` returned (so `float_gc_pair` applies to `walk`'s next two
calls). -/
theorem one_op_growStack_pair {x}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.GrowStack x) pos sp start on_path first prev
      sub = ok (.Ok o, p', ar', sp', on', first', prev', sub')) :
    (∃ roots, o = .Step (.Gc opt_verify.seg.NONE roots (alloc.vec.Vec.new _) 0#u32)
      (alloc.vec.Vec.new _)) ∧
      ∃ keep, mach_verify.segprod.push_rt_clobbers p first prev keep = ok (.Ok (), p', first', prev') := by
  unfold mach_verify.segprod.one_op at h
  dsimp only at h
  obtain ⟨args, _, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨⟨r, p1, f1, q1⟩, hpr, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨cf, hcf, h⟩ := (bind_eq_ok _ _ _).mp h
  rcases branch_cases hcf with ⟨v, rfl, rfl⟩ | ⟨c, rfl, rfl⟩
  · dsimp only at h
    obtain ⟨⟨roots, ar1⟩, _, h⟩ := (bind_eq_ok _ _ _).mp h
    cases Result.ok_injective h
    exact ⟨⟨roots, rfl⟩, _, hpr⟩
  · dsimp only at h
    obtain ⟨r1, hr, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨c', rfl⟩ := residual_err hr
    simp at h

/-- Shared tail of `CallRt Yield` / `CallRt GcAlloc` after the safepoint checks. -/
theorem collect_tail {p : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena} {safepoint first prev first' prev' : Std.U32}
    {sp sp' : Std.I64} {on_path on' : alloc.vec.Vec Std.U32}
    {sub sub' : alloc.vec.Vec mach_verify.segprod.Task} {o p'}
    (h : (do
        let s ← lift (Array.to_slice (Std.Array.empty Std.U32))
        let (r, p1, first1, prev1) ← mach_verify.segprod.push_rt_clobbers p first prev s
        let cf ← core.result.Result.Insts.CoreOpsTry.branch r
        match cf with
        | core.ops.control_flow.ControlFlow.Continue _ =>
          let (roots, ar1) ← mach_verify.segprod.gc_roots p1 mf ar safepoint sp
          ok (core.result.Result.Ok (mach_verify.segprod.Op.Step
            (opt_verify.seg.StepKind.Gc safepoint roots (alloc.vec.Vec.new opt_verify.seg.Loc) 0#u32)
            (alloc.vec.Vec.new opt_verify.seg.Write)), p1, ar1, sp, on_path, first1, prev1, sub)
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r1 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
            mach_verify.segprod.Op (core.convert.FromSame Std.U16) residual
          ok (r1, p1, ar, sp, on_path, first1, prev1, sub)) =
        ok (.Ok o, p', ar', sp', on', first', prev', sub')) :
    (∃ roots, o = .Step (.Gc safepoint roots (alloc.vec.Vec.new _) 0#u32) (alloc.vec.Vec.new _)) ∧
      ∃ keep, mach_verify.segprod.push_rt_clobbers p first prev keep = ok (.Ok (), p', first', prev') := by
  obtain ⟨s, _, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨⟨r, p1, f1, q1⟩, hpr, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨cf, hcf, h⟩ := (bind_eq_ok _ _ _).mp h
  rcases branch_cases hcf with ⟨v, rfl, rfl⟩ | ⟨c, rfl, rfl⟩
  · dsimp only at h
    obtain ⟨⟨roots, ar1⟩, _, h⟩ := (bind_eq_ok _ _ _).mp h
    cases Result.ok_injective h
    exact ⟨⟨roots, rfl⟩, _, hpr⟩
  · dsimp only at h
    obtain ⟨r1, hr, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨c', rfl⟩ := residual_err hr
    simp at h

/-- **`CallRt Yield`**: as `GrowStack`, the `Gc` step carrying the call's safepoint. -/
theorem one_op_yield_pair {safepoint}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.CallRt .Yield safepoint) pos sp start on_path
      first prev sub = ok (.Ok o, p', ar', sp', on', first', prev', sub')) :
    (∃ roots, o = .Step (.Gc safepoint roots (alloc.vec.Vec.new _) 0#u32) (alloc.vec.Vec.new _)) ∧
      ∃ keep, mach_verify.segprod.push_rt_clobbers p first prev keep = ok (.Ok (), p', first', prev') := by
  unfold mach_verify.segprod.one_op at h
  dsimp only at h
  split at h
  · simp at h
  · obtain ⟨i, _, h⟩ := (bind_eq_ok _ _ _).mp h
    split at h
    · simp at h
    · exact collect_tail h

/-- **`CallRt GcAlloc`**: as `CallRt Yield`. -/
theorem one_op_gcAlloc_pair {safepoint}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.CallRt .GcAlloc safepoint) pos sp start on_path
      first prev sub = ok (.Ok o, p', ar', sp', on', first', prev', sub')) :
    (∃ roots, o = .Step (.Gc safepoint roots (alloc.vec.Vec.new _) 0#u32) (alloc.vec.Vec.new _)) ∧
      ∃ keep, mach_verify.segprod.push_rt_clobbers p first prev keep = ok (.Ok (), p', first', prev') := by
  unfold mach_verify.segprod.one_op at h
  dsimp only at h
  split at h
  · simp at h
  · obtain ⟨i, _, h⟩ := (bind_eq_ok _ _ _).mp h
    split at h
    · simp at h
    · exact collect_tail h

/-! ## The wirings: `walk`'s loop iteration and the `jcc` stub -/

theorem clone_op (op : beamc_core.mach.MachOp) : mach.MachOp.Insts.CoreCloneClone.clone op = ok op := by
  cases op <;>
    simp [mach.MachOp.Insts.CoreCloneClone.clone, mach.AluOp.Insts.CoreCloneClone.clone,
      mach.ShiftOp.Insts.CoreCloneClone.clone, mach.Cond.Insts.CoreCloneClone.clone,
      mach.RtSym.Insts.CoreCloneClone.clone, mach.SymRef.Insts.CoreCloneClone.clone,
      mach.FloatBin.Insts.CoreCloneClone.clone, lift]

/-- **RT-STUB-FLOAT-GC-PAIR, `walk`'s loop** (`segprod.rs:1283-1287`): an iteration of `walk` at an op
whose `one_op` is `push_rt_clobbers` followed by `Op.Step (Gc …)` (`one_op_growStack_pair`,
`one_op_yield_pair`, `one_op_gcAlloc_pair`) either stops the walk (`going = false`: `one_op` or
`push_step` failed, or `pos` is past the ops), or leaves the Float step `push_rt_clobbers` pushed
(at the old length of `p.steps`) with `next` the pushed `Gc` step, the new `prev`. -/
theorem walk_float_gc {mf : BeamcCore.Mach.mach.PhysMachFunction} {sigs : Slice (Std.U32 × Std.U32)}
    {atoms : Slice String} {start : Std.Usize} {p : mach_verify.segprod.Prod}
    {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {sub : alloc.vec.Vec mach_verify.segprod.Task}
    {pos : Std.Usize} {sp : Std.I64} {on_path : alloc.vec.Vec Std.U32} {first prev : Std.U32}
    {err : Std.U16} {op : beamc_core.mach.MachOp}
    {p3 : mach_verify.segprod.Prod} {ar3 : BeamcCore.Opt.ssa_sym.sym.Arena}
    {sub3 : alloc.vec.Vec mach_verify.segprod.Task} {pos3 : Std.Usize} {sp3 : Std.I64}
    {on3 : alloc.vec.Vec Std.U32} {first3 prev3 : Std.U32} {going3 : Bool} {err3 : Std.U16}
    (hop : mf.ops.val[pos.val]? = some op)
    (hk : ∀ o p1 ar1 sp1 on1 f1 q1 sub1,
      mach_verify.segprod.one_op p mf sigs atoms ar op pos sp start on_path first prev sub =
        ok (.Ok o, p1, ar1, sp1, on1, f1, q1, sub1) →
      (∃ sp' roots, o = .Step (.Gc sp' roots (alloc.vec.Vec.new _) 0#u32) (alloc.vec.Vec.new _)) ∧
      ∃ keep, mach_verify.segprod.push_rt_clobbers p first prev keep = ok (.Ok (), p1, f1, q1))
    (h : mach_verify.segprod.walk_loop.body mf sigs atoms start p ar sub pos sp on_path first prev
      true err = ok (ControlFlow.cont (p3, ar3, sub3, pos3, sp3, on3, first3, prev3, going3, err3))) :
    going3 = false ∨
      ∃ q : Std.U32, q.val = p.steps.val.length ∧
        (∃ st : opt_verify.seg.SymStep, p3.steps.val[q.val]? = some st ∧
          st.kind = .Float ∧ st.next = prev3) ∧
        ∃ sg : opt_verify.seg.SymStep, p3.steps.val[prev3.val]? = some sg ∧
          ∃ sp' roots, sg.kind = .Gc sp' roots (alloc.vec.Vec.new _) 0#u32 := by
  unfold mach_verify.segprod.walk_loop.body at h
  simp only [↓reduceIte] at h
  split at h
  · left; simp at h; exact h.2.2.2.2.2.2.2.2.1
  obtain ⟨mo, hmo, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨op', hop', h⟩ := (bind_eq_ok _ _ _).mp h
  rw [clone_op] at hop'
  cases Result.ok_injective hop'
  have e : mo = op := by
    have := vidx_some hmo; rw [hop] at this; exact (Option.some.inj this).symm
  subst e
  obtain ⟨⟨r, p1, ar1, sp1, on1, f1, q1, sub1⟩, hone, h⟩ := (bind_eq_ok _ _ _).mp h
  cases r with
  | Err e => left; simp at h; exact h.2.2.2.2.2.2.2.2.1
  | Ok o =>
  obtain ⟨⟨sp', roots, rfl⟩, keep, hpr⟩ := hk _ _ _ _ _ _ _ _ hone
  obtain ⟨⟨r1, p2⟩, hps, h⟩ := (bind_eq_ok _ _ _).mp h
  cases r1 with
  | Err e => left; simp at h; exact h.2.2.2.2.2.2.2.2.1
  | Ok g =>
  obtain ⟨⟨p4, f4⟩, hl, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨pos1, -, h⟩ := (bind_eq_ok _ _ _).mp h
  have e := Result.ok_injective h
  simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
  obtain ⟨rfl, -, -, -, -, -, -, rfl, -, -⟩ := e
  right
  obtain ⟨⟨st, h1, h2, h3⟩, sg, h4, h5⟩ := float_gc_pair hpr hps hl
  exact ⟨q1, (push_rt_clobbers_ok hpr).1, ⟨st, h1, h2, h3⟩, sg, h4, sp', roots, h5⟩

/-- `link` changes no step other than `prev`. -/
theorem link_ne {p : mach_verify.segprod.Prod} {first prev i p1 first1}
    (h : mach_verify.segprod.link p first prev i = ok (p1, first1)) :
    ∀ b : Nat, b ≠ prev.val → p1.steps.val[b]? = p.steps.val[b]? := by
  intro b hb
  unfold mach_verify.segprod.link at h
  obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
  split at h
  · obtain ⟨i1, hi1, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨⟨ss, back⟩, hm, h⟩ := (bind_eq_ok _ _ _).mp h
    cases Result.ok_injective h
    have hi1' : i1 = UScalar.cast .Usize prev := by
      exact (Result.ok_injective hi1).symm
    have hiv : i1.val = prev.val := by
      subst hi1'; simp only [UScalar.cast_val_eq]
      apply Nat.mod_eq_of_lt
      have hp : prev.val < 4294967296 := by scalar_tac
      have hb : 4294967296 ≤ 2 ^ UScalarTy.Usize.numBits := by
        have h32 : (4294967296 : Nat) = 2 ^ 32 := by rfl
        rw [h32]
        apply Nat.pow_le_pow_right (by decide)
        rcases System.Platform.numBits_eq with h | h <;> simp [UScalarTy.numBits, h]
      omega
    obtain ⟨-, hset⟩ := vec_index_mut_ok hm
    have hset' := hset { ss with next := i }
    simp only at hset'
    show (back { ss with next := i }).val[b]? = _
    rw [hset', List.getElem?_set_ne (by rw [hiv]; exact Ne.symm hb)]
  · cases Result.ok_injective h
    rfl

/-- What the `jcc` stub leaves: the Float step `push_rt_clobbers` pushed (at the old length of
`p.steps`) has `next` the returned `prev`, and that step is a `Gc` step. -/
def StubPair (p p' : mach_verify.segprod.Prod) (prev' : Std.U32) : Prop :=
  ∃ q : Std.U32, q.val = p.steps.val.length ∧
    (∃ st : opt_verify.seg.SymStep, p'.steps.val[q.val]? = some st ∧
      st.kind = .Float ∧ st.next = prev') ∧
    ∃ sg : opt_verify.seg.SymStep, p'.steps.val[prev'.val]? = some sg ∧
      ∃ sp roots room, sg.kind = .Gc sp roots (alloc.vec.Vec.new _) room

/-- The stub branch of `jcc` from `push_rt_clobbers` on (the same text in each of its four
copies; `heap_room` only reads `p1`): `float_gc_pair` on the `push_rt_clobbers ; push_step Gc ;
link` sequence, and the segment end after it (`push_edge` and its `link`, which rewrites only the
`Gc` step's `next`) or the `Goto` keep that pair. -/
theorem stub_tail {p : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {pos : Std.Usize} {stub : mach_verify.segprod.Stub} {first prev : Std.U32}
    {s1 : Slice Std.U32} {roots : alloc.vec.Vec opt_verify.seg.Loc}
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
                  stub.sp roots (alloc.vec.Vec.new opt_verify.seg.Loc) room)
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
    StubPair p p' prev' := by
  obtain ⟨⟨r, p1, f1, q1⟩, hpr, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨cf, hcf, h⟩ := (bind_eq_ok _ _ _).mp h
  rcases branch_cases hcf with ⟨v, rfl, rfl⟩ | ⟨c, rfl, rfl⟩
  · cases v
    dsimp only at h
    obtain ⟨room, -, h⟩ := (bind_eq_ok _ _ _).mp h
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
          obtain ⟨-, rfl, -, -, rfl, -⟩ := e
          have pre := push_end_prefix (push_edge_ok_end hpe)
          refine ⟨q1, hq, ⟨st, ?_, h2, h3⟩, ?_⟩
          · rw [link_ne hl2 _ hqg]; exact pre _ _ h1
          · obtain ⟨sg', hsg', hk'⟩ := link_kind hl2 _ _ (pre _ _ h4)
            exact ⟨sg', hsg', _, _, _, by rw [hk', h5]⟩
        · dsimp only at h
          obtain ⟨r3, hr, h⟩ := (bind_eq_ok _ _ _).mp h
          obtain ⟨c', rfl⟩ := residual_err hr
          simp at h
      · obtain ⟨a, -, h⟩ := (bind_eq_ok _ _ _).mp h
        split at h
        · simp at h
        · have e := Result.ok_injective h
          simp only [Prod.mk.injEq] at e
          obtain ⟨-, rfl, -, -, rfl, -⟩ := e
          exact ⟨q1, hq, ⟨st, h1, h2, h3⟩, sg, h4, _, _, _, h5⟩
    · dsimp only at h
      obtain ⟨r2, hr, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨c', rfl⟩ := residual_err hr
      simp at h
  · dsimp only at h
    obtain ⟨r1, hr, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨c', rfl⟩ := residual_err hr
    simp at h

/-- **RT-STUB-FLOAT-GC-PAIR, the `jcc` stub** (`segprod.rs:1941-1944`): when `jcc` jumps to an
out-of-line stub (`stub_at` finds one) and returns `Ok`, the producer state it returns carries the
Float step `push_rt_clobbers` pushed (at the old length of `p.steps`) with `next` the returned
`prev`, a `Gc` step: in all four copies of the branch (collecting or not, with or without a
safepoint), and after the segment end (`push_edge` + `link`) or the `Goto` back. -/
theorem jcc_stub_float_gc {p : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {pos : Std.Usize} {s : Std.I64}
    {cond : beamc_core.mach.Cond} {label : Std.U32} {on_path : alloc.vec.Vec Std.U32}
    {first prev : Std.U32} {sub : alloc.vec.Vec mach_verify.segprod.Task}
    {stub : mach_verify.segprod.Stub} {o p' ar' first' prev' sub'}
    (hst : mach_verify.segprod.stub_at p mf label = ok (some stub))
    (h : mach_verify.segprod.jcc p mf ar pos s cond label on_path first prev sub =
      ok (.Ok o, p', ar', first', prev', sub')) :
    StubPair p p' prev' := by
  unfold mach_verify.segprod.jcc at h
  obtain ⟨o0, ho, h⟩ := (bind_eq_ok _ _ _).mp h
  rw [hst] at ho
  cases Result.ok_injective ho
  dsimp only at h
  -- Each branch is the `gc_roots NONE` shape or the `jcc_loop0 ; gc_roots ; jcc_loop1 (save-slot
  -- addresses) ; jcc_loop2` shape (or their copies 3 / 4 / 5), behind `stub_slots_ok`
  -- and `falls_to`.
  split at h
  · split at h
    · simp at h
    · obtain ⟨i, -, h⟩ := (bind_eq_ok _ _ _).mp h
      try dsimp only at h
      split at h
      · simp at h
      · obtain ⟨b, -, h⟩ := (bind_eq_ok _ _ _).mp h
        split at h
        · obtain ⟨b1, -, h⟩ := (bind_eq_ok _ _ _).mp h
          split at h
          · (try split at h) <;> first
              | (obtain ⟨⟨roots, ar1⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
                 obtain ⟨keep, -, h⟩ := (bind_eq_ok _ _ _).mp h
                 exact stub_tail h)
              | (obtain ⟨rs, -, h⟩ := (bind_eq_ok _ _ _).mp h
                 obtain ⟨⟨more, ar1⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
                 obtain ⟨⟨ar2, addrs⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
                 obtain ⟨roots, -, h⟩ := (bind_eq_ok _ _ _).mp h
                 obtain ⟨keep, -, h⟩ := (bind_eq_ok _ _ _).mp h
                 exact stub_tail h)
          · simp at h
        · simp at h
  · obtain ⟨b, -, h⟩ := (bind_eq_ok _ _ _).mp h
    split at h
    · obtain ⟨b1, -, h⟩ := (bind_eq_ok _ _ _).mp h
      split at h
      · (try split at h) <;> first
          | (obtain ⟨⟨roots, ar1⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
             obtain ⟨keep, -, h⟩ := (bind_eq_ok _ _ _).mp h
             exact stub_tail h)
          | (obtain ⟨rs, -, h⟩ := (bind_eq_ok _ _ _).mp h
             obtain ⟨⟨more, ar1⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
             obtain ⟨⟨ar2, addrs⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
             obtain ⟨roots, -, h⟩ := (bind_eq_ok _ _ _).mp h
             obtain ⟨keep, -, h⟩ := (bind_eq_ok _ _ _).mp h
             exact stub_tail h)
      · simp at h
    · simp at h

end BeamcProofs.RouteB.E2
