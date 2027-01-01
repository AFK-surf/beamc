import BeamcCore.CertCheck.Funs
import BeamcProofs.Ssa.VerifyCommon

/-!
# E2 producer, control and exits: what `segprod.one_op` emits (L1; T4, T10)

The producer half of the E2 translation lemmas for the control and exit patterns of
`mach_verify::segprod` (pattern table in `segprod.rs`; split L1 / LV agreed 12-14 14:25). Each lemma reads a
successful run of the extracted `one_op` on one op and says what it emitted:

* **T10 exits**: `Ret`, `TailJmpFunc f`, `Trap` end the segment with `SegEnd.Return vals` (`vals`
  from `ret_words`), `SegEnd.TailCall (.Direct f) [] args` (`args` from `arg_words`) and
  `SegEnd.Unreachable`: one new row of `p.ends`, the walk stops (`Op.Done`).
* **T4 jumps**: `Jmp L` either ends the segment with `SegEnd.Edge L []` (a cut label) or continues at
  `L`'s position (`Op.Goto`), emitting nothing; a `Label` that is not a cut emits nothing.
* **T4 `Jcc c L`** (no cold stub, not folded into a call's exception check): one `Branch` step on
  `SetCC(c, InFlags, InFlags)` (`jcc_branch`), its `else` arm the walk from `pos + 1`, its `then`
  arm the walk from `L` or the end `Edge L []` at a cut label. Rule 9 reads the branch choice.

The machine half (what `MachStep` does at these ops) and the walk invariant (`Coh`, `Pins`) are
combined with these in the rule 6 / 10 interface (P1 12-14 14:23).
-/

open Aeneas Aeneas.Std Result

namespace BeamcProofs.RouteB.E2

open BeamcCore.CertCheck
open BeamcProofs.Ssa (bind_eq_ok)

/-! ## Helpers on the extracted code -/

theorem branch_cases {T E} {r : core.result.Result T E} {cf}
    (h : core.result.Result.Insts.CoreOpsTry.branch r = ok cf) :
    (∃ v, r = .Ok v ∧ cf = .Continue v) ∨ (∃ e, r = .Err e ∧ cf = .Break (.Err e)) := by
  cases r with
  | Ok v =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch] at h
    exact .inl ⟨v, rfl, (Result.ok_injective h).symm⟩
  | Err e =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch] at h
    exact .inr ⟨e, rfl, (Result.ok_injective h).symm⟩

theorem residual_err {α E F : Type} {inst : core.convert.From F E}
    {residual : core.result.Result Never E} {v : core.result.Result α F}
    (run : core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual α inst
      residual = ok v) :
    ∃ e, v = .Err e := by
  cases residual with
  | Ok x => cases x
  | Err e =>
    simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
    obtain ⟨w, _, run⟩ := (bind_eq_ok _ _ _).mp run
    exact ⟨w, (Result.ok_injective run).symm⟩

theorem vec_push_val {α} {v : alloc.vec.Vec α} {x : α} {w : alloc.vec.Vec α}
    (h : alloc.vec.Vec.push v x = ok w) : w.val = v.val ++ [x] := by
  unfold alloc.vec.Vec.push at h
  try dsimp only at h
  split at h
  · rw [← Result.ok_injective h]; simp
  · simp at h

theorem sidx_ok {α} {s : Slice α} {i : Std.Usize} {x : α} (h : Slice.index_usize s i = ok x) :
    ∃ hi : i.val < s.val.length, x = s.val[i.val] := by
  unfold Slice.index_usize at h
  rcases hx : s.val[i.val]? with _ | y
  · have : s[i]? = s.val[i.val]? := rfl
    rw [this, hx] at h; simp at h
  · have : s[i]? = s.val[i.val]? := rfl
    rw [this, hx] at h
    obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp hx
    exact ⟨hi, (Result.ok_injective h).symm⟩

theorem vec_index_mut_ok {α} {v : alloc.vec.Vec α} {i : Usize} {p : α × (α → alloc.vec.Vec α)}
    (h : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice α) v i = ok p) :
    i.val < v.val.length ∧ ∀ y, (p.2 y).val = v.val.set i.val y := by
  rw [alloc.vec.Vec.index_mut_slice_index] at h
  unfold alloc.vec.Vec.index_mut_usize at h
  obtain ⟨x, hx, h⟩ := (bind_eq_ok _ _ _).mp h
  have hx' : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i = ok x := by
    rw [alloc.vec.Vec.index_slice_index]; exact hx
  obtain ⟨hi, _⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hx'
  refine ⟨hi, fun y => ?_⟩
  rw [← Result.ok_injective h]
  simp

theorem vec_index_mut_val {α} {v : alloc.vec.Vec α} {i : Usize} {p : α × (α → alloc.vec.Vec α)}
    (h : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice α) v i = ok p) :
    ∃ hi : i.val < v.val.length, p.1 = v.val[i.val] := by
  rw [alloc.vec.Vec.index_mut_slice_index] at h
  unfold alloc.vec.Vec.index_mut_usize at h
  obtain ⟨x, hx, h⟩ := (bind_eq_ok _ _ _).mp h
  have hx' : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i = ok x := by
    rw [alloc.vec.Vec.index_slice_index]; exact hx
  obtain ⟨hi, rfl⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hx'
  refine ⟨hi, ?_⟩
  rw [← Result.ok_injective h]

/-- `push_step` leaves the segment ends alone. -/
theorem push_step_ends {p : mach_verify.segprod.Prod} {kind ws r p1}
    (h : mach_verify.segprod.push_step p kind ws = ok (r, p1)) : p1.ends = p.ends := by
  unfold mach_verify.segprod.push_step at h
  try simp only [] at h
  split at h
  · cases Result.ok_injective h; rfl
  · obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
    cases Result.ok_injective h; rfl

/-- `link` leaves the segment ends alone. -/
theorem link_ends {p : mach_verify.segprod.Prod} {first prev i p1 first1}
    (h : mach_verify.segprod.link p first prev i = ok (p1, first1)) : p1.ends = p.ends := by
  unfold mach_verify.segprod.link at h
  obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
  split at h
  · obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
    cases Result.ok_injective h; rfl
  · cases Result.ok_injective h; rfl

/-- `push_end` that succeeds appends one row `(id, e)` to the ends. -/
theorem push_end_ok {p : mach_verify.segprod.Prod} {e : opt_verify.seg.SegEnd} {r p1}
    (h : mach_verify.segprod.push_end p e = ok (r, p1)) :
    (∃ i, r = .Ok i ∧ p1.ends.val = p.ends.val ++ [(i, e)]) ∨ ∃ c, r = .Err c := by
  unfold mach_verify.segprod.push_end at h
  obtain ⟨⟨r0, p0⟩, hps, h⟩ := (bind_eq_ok _ _ _).mp h
  have keep := push_step_ends hps
  obtain ⟨cf, hcf, h⟩ := (bind_eq_ok _ _ _).mp h
  rcases branch_cases hcf with ⟨v, rfl, rfl⟩ | ⟨c, rfl, rfl⟩
  · obtain ⟨w, hw, h⟩ := (bind_eq_ok _ _ _).mp h
    cases Result.ok_injective h
    refine .inl ⟨v, rfl, ?_⟩
    rw [vec_push_val hw, keep]
  · obtain ⟨r1, hr, h⟩ := (bind_eq_ok _ _ _).mp h
    cases Result.ok_injective h
    obtain ⟨c', rfl⟩ := residual_err hr
    exact .inr ⟨c', rfl⟩

theorem usub_val {x z : Std.Usize} (h : x - 1#usize = ok z) : z.val = x.val - 1 := by
  have e := UScalar.sub_equiv x 1#usize
  rw [h] at e
  simp at e; omega

/-- The step at index `b` has a kind satisfying `P`. -/
def KindAt (p : mach_verify.segprod.Prod) (b : Nat) (P : opt_verify.seg.StepKind → Prop) : Prop :=
  ∃ st, p.steps.val[b]? = some st ∧ P st.kind

/-- `push_step` that succeeds appends the step at index `i = old length`, and keeps every other
field. -/
theorem push_step_ok {p : mach_verify.segprod.Prod} {kind ws i p1}
    (h : mach_verify.segprod.push_step p kind ws = ok (.Ok i, p1)) :
    p1.steps.val = p.steps.val ++
      [⟨kind, ws, opt_verify.seg.NONE, opt_verify.seg.NONE, opt_verify.seg.NONE⟩] ∧
    i.val = p.steps.val.length ∧ p1.ends = p.ends ∧ p1.exc_branches = p.exc_branches := by
  unfold mach_verify.segprod.push_step at h
  try simp only [] at h
  split at h
  · have h' := Result.ok_injective h
    simp only [Prod.mk.injEq] at h'
    cases h'.1
  · rename_i lt
    obtain ⟨v, hv, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨i2, hi2, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨i3, hi3, h⟩ := (bind_eq_ok _ _ _).mp h
    have h' := Result.ok_injective h
    simp only [Prod.mk.injEq, core.result.Result.Ok.injEq] at h'
    obtain ⟨ei, rfl⟩ := h'
    subst ei
    have vv := vec_push_val hv
    have e2 := usub_val hi2
    have e3 : UScalar.cast .U32 i2 = i3 := by
      first | exact Result.ok_injective hi3 | (simp only [lift] at hi3; exact Result.ok_injective hi3)
    have lenv : (alloc.vec.Vec.len v).val = v.val.length := by simp [alloc.vec.Vec.len]
    have lenp : (alloc.vec.Vec.len p.steps).val = p.steps.val.length := by simp [alloc.vec.Vec.len]
    have small : p.steps.val.length < 20000 := by
      have : ¬ (alloc.vec.Vec.len p.steps ≥ mach_verify.segprod.MAX_STEPS) := lt
      simp only [mach_verify.segprod.MAX_STEPS, ge_iff_le, not_le] at this
      have := this
      scalar_tac
    refine ⟨vv, ?_, rfl, rfl⟩
    rw [← e3, UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by
      rw [e2, lenv, vv]; simp; scalar_tac), e2, lenv, vv]
    simp

/-- `push_step` keeps the steps already there. -/
theorem push_step_prefix {p : mach_verify.segprod.Prod} {kind ws r p1}
    (h : mach_verify.segprod.push_step p kind ws = ok (r, p1)) :
    ∀ (b : Nat) (st : opt_verify.seg.SymStep), p.steps.val[b]? = some st → p1.steps.val[b]? = some st := by
  intro b st hb
  unfold mach_verify.segprod.push_step at h
  try simp only [] at h
  split at h
  · cases Result.ok_injective h; exact hb
  · obtain ⟨v, hv, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
    cases Result.ok_injective h
    show v.val[b]? = some st
    rw [vec_push_val hv, List.getElem?_append_left (List.getElem?_eq_some_iff.mp hb).1, hb]

/-- `link` only rewrites the `next` of step `prev`: every step keeps its kind. -/
theorem link_kind {p : mach_verify.segprod.Prod} {first prev i p1 first1}
    (h : mach_verify.segprod.link p first prev i = ok (p1, first1)) :
    ∀ (b : Nat) (st : opt_verify.seg.SymStep), p.steps.val[b]? = some st → ∃ st', p1.steps.val[b]? = some st' ∧ st'.kind = st.kind := by
  intro b st hb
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
    show ∃ st', (back { ss with next := i }).val[b]? = some st' ∧ st'.kind = st.kind
    rw [hset']
    by_cases e : b = i1.val
    · subst e
      rw [List.getElem?_eq_getElem hi] at hb
      cases Option.some.inj hb
      exact ⟨{ ss with next := i }, by simp [hi], by rw [hss']⟩
    · exact ⟨st, by rw [List.getElem?_set_ne (Ne.symm e), hb], rfl⟩
  · cases Result.ok_injective h
    exact ⟨st, hb, rfl⟩

/-- `push_end` keeps the steps already there. -/
theorem push_end_prefix {p : mach_verify.segprod.Prod} {e : opt_verify.seg.SegEnd} {r p1}
    (h : mach_verify.segprod.push_end p e = ok (r, p1)) :
    ∀ (b : Nat) (st : opt_verify.seg.SymStep), p.steps.val[b]? = some st → p1.steps.val[b]? = some st := by
  intro b st hb
  unfold mach_verify.segprod.push_end at h
  obtain ⟨⟨r0, p0⟩, hps, h⟩ := (bind_eq_ok _ _ _).mp h
  have pre := push_step_prefix hps b st hb
  obtain ⟨cf, hcf, h⟩ := (bind_eq_ok _ _ _).mp h
  rcases branch_cases hcf with ⟨v, rfl, rfl⟩ | ⟨c, rfl, rfl⟩
  · obtain ⟨w, -, h⟩ := (bind_eq_ok _ _ _).mp h
    cases Result.ok_injective h
    exact pre
  · obtain ⟨r1, -, h⟩ := (bind_eq_ok _ _ _).mp h
    cases Result.ok_injective h
    exact pre

theorem add1_val {k k1 : Std.Usize} (h : k + 1#usize = ok k1) : k1.val = k.val + 1 := by
  have := UScalar.add_equiv k 1#usize
  rw [h] at this; simp at this; simpa using this.2.1

/-- `cut_of` reads only the producer's `cut_of` table. -/
theorem cut_of_congr {p q : mach_verify.segprod.Prod} (h : q.cut_of = p.cut_of) (l : Std.U32) :
    mach_verify.segprod.cut_of q l = mach_verify.segprod.cut_of p l := by
  unfold mach_verify.segprod.cut_of
  rw [h]

theorem push_step_cut_of {p : mach_verify.segprod.Prod} {kind ws r p1}
    (h : mach_verify.segprod.push_step p kind ws = ok (r, p1)) : p1.cut_of = p.cut_of := by
  unfold mach_verify.segprod.push_step at h
  try simp only [] at h
  split at h
  · cases Result.ok_injective h; rfl
  · obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
    cases Result.ok_injective h; rfl

theorem link_cut_of {p : mach_verify.segprod.Prod} {first prev i p1 first1}
    (h : mach_verify.segprod.link p first prev i = ok (p1, first1)) : p1.cut_of = p.cut_of := by
  unfold mach_verify.segprod.link at h
  obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
  split at h
  · obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
    cases Result.ok_injective h; rfl
  · cases Result.ok_injective h; rfl

/-- The common tail of `one_op`'s end cases: `push_end p e`, then `link` on success, the
residual on failure. A run ending in `Ok o` ends in `Done`, keeps the other outputs, and has
appended one end row `(i, e)`. -/
theorem end_tail {p : mach_verify.segprod.Prod} {e : opt_verify.seg.SegEnd} {first prev : Std.U32}
    {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {sp : Std.I64} {on_path : alloc.vec.Vec Std.U32}
    {sub : alloc.vec.Vec mach_verify.segprod.Task}
    {o : mach_verify.segprod.Op} {p' : mach_verify.segprod.Prod}
    {ar' : BeamcCore.Opt.ssa_sym.sym.Arena} {sp' : Std.I64} {on' : alloc.vec.Vec Std.U32}
    {first' prev' : Std.U32} {sub' : alloc.vec.Vec mach_verify.segprod.Task}
    (h : (do
      let (r, p1) ← mach_verify.segprod.push_end p e
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let (p2, first1) ← mach_verify.segprod.link p1 first prev val
        ok (core.result.Result.Ok mach_verify.segprod.Op.Done, p2, ar, sp, on_path, first1, prev,
          sub)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r1 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          mach_verify.segprod.Op (core.convert.FromSame Std.U16) residual
        ok (r1, p1, ar, sp, on_path, first, prev, sub)) =
      ok (core.result.Result.Ok o, p', ar', sp', on', first', prev', sub')) :
    o = .Done ∧ ar' = ar ∧ sp' = sp ∧ prev' = prev ∧ ∃ i, p'.ends.val = p.ends.val ++ [(i, e)] := by
  obtain ⟨⟨r, p1⟩, hpe, h⟩ := (bind_eq_ok _ _ _).mp h
  try dsimp only at h
  obtain ⟨cf, hcf, h⟩ := (bind_eq_ok _ _ _).mp h
  rcases push_end_ok hpe with ⟨i, rfl, ends⟩ | ⟨c, rfl⟩
  · rcases branch_cases hcf with ⟨v, hv, rfl⟩ | ⟨c, hc, -⟩
    · cases hv
      obtain ⟨⟨p2, f1⟩, hl, h⟩ := (bind_eq_ok _ _ _).mp h
      try dsimp only at h
      have h' := Result.ok_injective h
      simp only [Prod.mk.injEq, core.result.Result.Ok.injEq] at h'
      obtain ⟨rfl, rfl, rfl, rfl, -, -, rfl, -⟩ := h'
      exact ⟨rfl, rfl, rfl, rfl, i, by rw [link_ends hl, ends]⟩
    · cases hc
  · rcases branch_cases hcf with ⟨v, hv, -⟩ | ⟨c', -, rfl⟩
    · cases hv
    · dsimp only at h
      obtain ⟨r1, hr, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨c'', rfl⟩ := residual_err hr
      simp at h

/-- `push_edge` accepting: the segment end it pushes is `push_end`'s (the offset check passed). -/
theorem push_edge_ok_end {p p1 : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {block : Std.U32} {s : Std.I64} {v : Std.U32}
    (h : mach_verify.segprod.push_edge p mf block s = ok (.Ok v, p1)) :
    mach_verify.segprod.push_end p (.Edge block (alloc.vec.Vec.new Std.U32)) = ok (.Ok v, p1) := by
  unfold mach_verify.segprod.push_edge at h
  obtain ⟨o, -, h⟩ := (bind_eq_ok _ _ _).mp h
  split at h
  · simp at h
  · exact h

/-- `end_tail` for a segment end through `push_edge` (`Edge block []`, the offset checked). -/
theorem edge_tail {p : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {block first prev : Std.U32}
    {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {sp : Std.I64} {on_path : alloc.vec.Vec Std.U32}
    {sub : alloc.vec.Vec mach_verify.segprod.Task}
    {o : mach_verify.segprod.Op} {p' : mach_verify.segprod.Prod}
    {ar' : BeamcCore.Opt.ssa_sym.sym.Arena} {sp' : Std.I64} {on' : alloc.vec.Vec Std.U32}
    {first' prev' : Std.U32} {sub' : alloc.vec.Vec mach_verify.segprod.Task}
    (h : (do
      let (r, p1) ← mach_verify.segprod.push_edge p mf block sp
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let (p2, first1) ← mach_verify.segprod.link p1 first prev val
        ok (core.result.Result.Ok mach_verify.segprod.Op.Done, p2, ar, sp, on_path, first1, prev,
          sub)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r1 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          mach_verify.segprod.Op (core.convert.FromSame Std.U16) residual
        ok (r1, p1, ar, sp, on_path, first, prev, sub)) =
      ok (core.result.Result.Ok o, p', ar', sp', on', first', prev', sub')) :
    o = .Done ∧ ar' = ar ∧ sp' = sp ∧ prev' = prev ∧
      ∃ i, p'.ends.val = p.ends.val ++ [(i, .Edge block (alloc.vec.Vec.new Std.U32))] := by
  obtain ⟨⟨r, p1⟩, hpe, h2⟩ := (bind_eq_ok _ _ _).mp h
  try dsimp only at h2
  obtain ⟨cf, hcf, h2⟩ := (bind_eq_ok _ _ _).mp h2
  rcases branch_cases hcf with ⟨v, rfl, rfl⟩ | ⟨c, rfl, rfl⟩
  · have hpe' := push_edge_ok_end hpe
    obtain ⟨⟨p2, f1⟩, hl, h2⟩ := (bind_eq_ok _ _ _).mp h2
    try dsimp only at h2
    have h' := Result.ok_injective h2
    simp only [Prod.mk.injEq, core.result.Result.Ok.injEq] at h'
    obtain ⟨rfl, rfl, rfl, rfl, -, -, rfl, -⟩ := h'
    rcases push_end_ok hpe' with ⟨i, hi, ends⟩ | ⟨c', hc'⟩
    · cases hi
      exact ⟨rfl, rfl, rfl, rfl, _, by rw [link_ends hl, ends]⟩
    · cases hc'
  · dsimp only at h2
    obtain ⟨r1, hr, h2⟩ := (bind_eq_ok _ _ _).mp h2
    obtain ⟨c'', rfl⟩ := residual_err hr
    simp at h2

variable {p : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
  {sigs : Slice (Std.U32 × Std.U32)} {atoms : Slice String} {ar : BeamcCore.Opt.ssa_sym.sym.Arena}
  {pos : Std.Usize} {sp : Std.I64} {start : Std.Usize} {on_path : alloc.vec.Vec Std.U32}
  {first prev : Std.U32} {sub : alloc.vec.Vec mach_verify.segprod.Task}
  {o : mach_verify.segprod.Op} {p' : mach_verify.segprod.Prod}
  {ar' : BeamcCore.Opt.ssa_sym.sym.Arena} {sp' : Std.I64} {on' : alloc.vec.Vec Std.U32}
  {first' prev' : Std.U32} {sub' : alloc.vec.Vec mach_verify.segprod.Task}

/-! ## T10: the exits -/

/-- **T10 `Trap`**: the segment ends `Unreachable`. -/
theorem one_op_trap
    (h : mach_verify.segprod.one_op p mf sigs atoms ar .Trap pos sp start on_path first prev sub =
      ok (.Ok o, p', ar', sp', on', first', prev', sub')) :
    o = .Done ∧ ar' = ar ∧ sp' = sp ∧ ∃ i, p'.ends.val = p.ends.val ++ [(i, .Unreachable)] := by
  unfold mach_verify.segprod.one_op at h
  try dsimp only at h
  obtain ⟨h1, h2, h3, -, h5⟩ := end_tail h
  exact ⟨h1, h2, h3, h5⟩

/-- **T10 `Ret`**: the segment ends `Return vals`, `vals` the words `ret_words` reads (the return
locations at the producer's SP offset `sp`). -/
theorem one_op_ret
    (h : mach_verify.segprod.one_op p mf sigs atoms ar .Ret pos sp start on_path first prev sub =
      ok (.Ok o, p', ar', sp', on', first', prev', sub')) :
    o = .Done ∧ sp' = sp ∧ ∃ vals, mach_verify.segprod.ret_words p ar mf.nrets sp = ok (.Ok vals, ar') ∧
      ∃ i, p'.ends.val = p.ends.val ++ [(i, .Return vals)] := by
  unfold mach_verify.segprod.one_op at h
  try dsimp only at h
  obtain ⟨⟨r, ar1⟩, hrw, h⟩ := (bind_eq_ok _ _ _).mp h
  try dsimp only at h
  obtain ⟨cf, hcf, h⟩ := (bind_eq_ok _ _ _).mp h
  rcases branch_cases hcf with ⟨vals, rfl, rfl⟩ | ⟨c, rfl, rfl⟩
  · dsimp only at h
    obtain ⟨h1, rfl, h3, -, h5⟩ := end_tail h
    exact ⟨h1, h3, vals, hrw, h5⟩
  · dsimp only at h
    obtain ⟨r1, hr, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨c', rfl⟩ := residual_err hr
    simp at h

/-- **T10 `TailJmpFunc f`**: the segment ends `TailCall (Direct f) [] args`, `args` the words
`arg_words` reads for `f`'s parameter count (`sigs[f].1`). -/
theorem one_op_tailJmpFunc {func : Std.U32}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.TailJmpFunc func) pos sp start on_path first
      prev sub = ok (.Ok o, p', ar', sp', on', first', prev', sub')) :
    o = .Done ∧ sp' = sp ∧ ∃ np nr, sigs.val[func.val]? = some (np, nr) ∧
      ∃ args, mach_verify.segprod.arg_words p ar np sp = ok (.Ok args, ar') ∧
      ∃ i, p'.ends.val = p.ends.val ++
        [(i, .TailCall (.Direct func) (alloc.vec.Vec.new Std.U64) args)] := by
  unfold mach_verify.segprod.one_op at h
  try dsimp only at h
  obtain ⟨i0, hi0, h⟩ := (bind_eq_ok _ _ _).mp h
  split at h
  · simp at h
  · rename_i inb
    obtain ⟨i2, hi2, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨⟨np, nr⟩, hsig, h⟩ := (bind_eq_ok _ _ _).mp h
    try dsimp only at h
    obtain ⟨⟨r, ar1⟩, haw, h⟩ := (bind_eq_ok _ _ _).mp h
    try dsimp only at h
    obtain ⟨cf, hcf, h⟩ := (bind_eq_ok _ _ _).mp h
    rcases branch_cases hcf with ⟨args, rfl, rfl⟩ | ⟨c, rfl, rfl⟩
    · dsimp only at h
      obtain ⟨h1, rfl, h3, -, h5⟩ := end_tail h
      refine ⟨h1, h3, np, nr, ?_, args, haw, h5⟩
      -- the signature row
      have e2 : UScalar.cast .Usize func = i2 := by
        first | exact Result.ok_injective hi2 | (simp only [lift] at hi2; exact Result.ok_injective hi2)
      have hv : i2.val = func.val := by
        rw [← e2]; exact UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by scalar_tac)
      obtain ⟨hlt, hx⟩ := sidx_ok hsig
      rw [← hv, List.getElem?_eq_getElem hlt, hx]
    · dsimp only at h
      obtain ⟨r1, hr, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨c', rfl⟩ := residual_err hr
      simp at h

/-! ## T4: jumps -/

/-- **T4 `Jmp L`**: a label with a cut `c` (`cut_of`) ends the segment with `Edge c []`; any other label is followed
(`Goto` its position, nothing emitted, the producer's state unchanged). -/
theorem one_op_jmp {label : Std.U32}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.Jmp label) pos sp start on_path first prev
      sub = ok (.Ok o, p', ar', sp', on', first', prev', sub')) :
    ar' = ar ∧ sp' = sp ∧
      ((o = .Done ∧ ∃ c, mach_verify.segprod.cut_of p label = ok c ∧ c ≠ opt_verify.seg.NONE ∧
          ∃ i, p'.ends.val = p.ends.val ++ [(i, .Edge c (alloc.vec.Vec.new Std.U32))]) ∨
        (∃ at_, o = .Goto at_ ∧ mach_verify.segprod.label_at p label = ok at_ ∧
          at_ ≠ mach_verify.segprod.NOPOS ∧
          mach_verify.segprod.cut_of p label = ok opt_verify.seg.NONE ∧ p' = p)) := by
  unfold mach_verify.segprod.one_op at h
  try dsimp only at h
  obtain ⟨at_, hat, h⟩ := (bind_eq_ok _ _ _).mp h
  split at h
  · simp at h
  · rename_i hne
    obtain ⟨c, hc, h⟩ := (bind_eq_ok _ _ _).mp h
    split at h
    · rename_i hcn
      obtain ⟨h1, h2, h3, -, h5⟩ := edge_tail h
      exact ⟨h2, h3, .inl ⟨h1, c, hc, by simpa using hcn, h5⟩⟩
    · rename_i hcn
      have hcn' : c = opt_verify.seg.NONE := UScalar.eq_of_val_eq (by simpa using hcn)
      subst hcn'
      have h' := Result.ok_injective h
      simp only [Prod.mk.injEq, core.result.Result.Ok.injEq] at h'
      obtain ⟨rfl, rfl, rfl, rfl, -⟩ := h'
      exact ⟨rfl, rfl, .inr ⟨at_, rfl, hat, hne, hc, rfl⟩⟩

/-- **T4 `Label l`**: at a label with a cut `c` (`cut_of`) other than the segment's own start the
segment ends with `Edge c []`; otherwise the walk continues at the next op (`Goto (pos + 1)`),
emitting nothing. -/
theorem one_op_label {l : Std.U32}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.Label l) pos sp start on_path first prev
      sub = ok (.Ok o, p', ar', sp', on', first', prev', sub')) :
    ar' = ar ∧ sp' = sp ∧
      ((o = .Done ∧ ∃ c, mach_verify.segprod.cut_of p l = ok c ∧ c ≠ opt_verify.seg.NONE ∧
          ∃ i, p'.ends.val = p.ends.val ++ [(i, .Edge c (alloc.vec.Vec.new Std.U32))]) ∨
        (∃ i, o = .Goto i ∧ i.val = pos.val + 1 ∧ p' = p)) := by
  unfold mach_verify.segprod.one_op at h
  try dsimp only at h
  obtain ⟨c, hc, h⟩ := (bind_eq_ok _ _ _).mp h
  split at h
  · split at h
    · rename_i hcn
      obtain ⟨h1, h2, h3, -, h5⟩ := edge_tail h
      exact ⟨h2, h3, .inl ⟨h1, c, hc, by simpa using hcn, h5⟩⟩
    ·
      obtain ⟨b, -, h⟩ := (bind_eq_ok _ _ _).mp h
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte] at h
        obtain ⟨on1, -, h⟩ := (bind_eq_ok _ _ _).mp h
        obtain ⟨i, hi, h⟩ := (bind_eq_ok _ _ _).mp h
        have e := Result.ok_injective h
        simp only [Prod.mk.injEq, core.result.Result.Ok.injEq] at e
        obtain ⟨rfl, rfl, rfl, rfl, -⟩ := e
        exact ⟨rfl, rfl, .inr ⟨i, rfl, add1_val hi, rfl⟩⟩
      · simp only [↓reduceIte] at h
        have e := Result.ok_injective h
        simp at e
  ·
    obtain ⟨b, -, h⟩ := (bind_eq_ok _ _ _).mp h
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨on1, -, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨i, hi, h⟩ := (bind_eq_ok _ _ _).mp h
      have e := Result.ok_injective h
      simp only [Prod.mk.injEq, core.result.Result.Ok.injEq] at e
      obtain ⟨rfl, rfl, rfl, rfl, -⟩ := e
      exact ⟨rfl, rfl, .inr ⟨i, rfl, add1_val hi, rfl⟩⟩
    · simp only [↓reduceIte] at h
      have e := Result.ok_injective h
      simp at e

/-! ## T4: `Jcc` -/

/-- The producer queued a task for an arm of branch step `b`: walk from op `pos` at SP offset
`sp`, and fix `b`'s `then` (`th`) or `else` arm. -/
def ArmTask (sub : alloc.vec.Vec mach_verify.segprod.Task) (pos : Nat) (sp : Std.I64) (b : Std.U32)
    (th : Bool) : Prop :=
  ∃ t ∈ sub.val, t.pos.val = pos ∧ t.sp = sp ∧ t.fix_step = b ∧ t.fix_then = th

set_option maxHeartbeats 1000000 in
/-- **T4 `Jcc cond L`, the branch case** (`L` is no cold stub, and the walk is not folded into a
call's exception check, T6 / T11): the producer emits one `Branch c` step `b`, `c` the node
`SetCC(cond, InFlags, InFlags)`, its `else` arm the walk from `pos + 1` and its `then` arm the walk
from `L`'s position, or the segment end `Edge L []` when `L` is a cut label (then `b`'s `then`
arm is that end row). When the branch is a call's exception check (`exc_check`), `b` is also
appended to `exc_branches` (not stated here). -/
theorem jcc_branch {p : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {pos : Std.Usize} {s : Std.I64} {cond : beamc_core.mach.Cond}
    {label : Std.U32} {on_path : alloc.vec.Vec Std.U32} {first prev : Std.U32}
    {sub : alloc.vec.Vec mach_verify.segprod.Task} {p' : mach_verify.segprod.Prod}
    {ar' : BeamcCore.Opt.ssa_sym.sym.Arena} {first' prev' : Std.U32}
    {sub' : alloc.vec.Vec mach_verify.segprod.Task}
    (stub : mach_verify.segprod.stub_at p mf label = ok none)
    (h : mach_verify.segprod.jcc p mf ar pos s cond label on_path first prev sub =
      ok (.Ok .Done, p', ar', first', prev', sub')) :
    ∃ tp, mach_verify.segprod.label_at p label = ok tp ∧ tp ≠ mach_verify.segprod.NOPOS ∧
    ∃ n f ar1 code c, certcheck_mach.in_flags = ok n ∧ ssa_sym.sym.Arena.intern ar n = ok (f, ar1) ∧
      ssa_sym.sym.cond_code cond = ok code ∧
      ssa_sym.sym.Arena.intern ar1 (.SetCC code f f) = ok (c, ar') ∧
    ∃ b : Std.U32, KindAt p' b.val (fun k => ∃ th el, k = .Branch c th el) ∧
      ArmTask sub' (pos.val + 1) s b false ∧
      ((mach_verify.segprod.cut_of p label = ok opt_verify.seg.NONE ∧
          ArmTask sub' tp.val s b true) ∨
        (∃ c1, mach_verify.segprod.cut_of p label = ok c1 ∧ c1 ≠ opt_verify.seg.NONE ∧
          ∃ i, p'.ends.val = p.ends.val ++ [(i, .Edge c1 (alloc.vec.Vec.new Std.U32))] ∧
            (KindAt p' b.val (fun k => ∃ el, k = .Branch c i el) ∨
              ∃ clob, KindAt p' b.val (fun k => ∃ el, k = .Branch c clob el) ∧
                KindAt p' clob.val (fun k => k = .Float)))) := by
  unfold mach_verify.segprod.jcc at h
  obtain ⟨o, ho, h⟩ := (bind_eq_ok _ _ _).mp h
  rw [stub] at ho
  cases Result.ok_injective ho
  try dsimp only at h
  obtain ⟨tp, htp, h⟩ := (bind_eq_ok _ _ _).mp h
  split at h
  · simp at h
  rename_i tpne
  obtain ⟨x, hfold, h⟩ := (bind_eq_ok _ _ _).mp h
  rcases x with ⟨p1, mf1, fold⟩
  -- the fold test leaves the producer alone
  have keep : p1 = p := by
    revert hfold
    split
    · intro hfold
      obtain ⟨bq, -, hfold⟩ := (bind_eq_ok _ _ _).mp hfold
      split at hfold
      · obtain ⟨_, -, hfold⟩ := (bind_eq_ok _ _ _).mp hfold
        obtain ⟨mo, -, hfold⟩ := (bind_eq_ok _ _ _).mp hfold
        obtain ⟨⟨p2, b1⟩, hm, hfold⟩ := (bind_eq_ok _ _ _).mp hfold
        have h' := Result.ok_injective hfold
        simp only [Prod.mk.injEq] at h'
        rw [← h'.1]
        cases mo <;> (try dsimp only at hm) <;>
          first
          | (have e := Result.ok_injective hm
             simp only [Prod.mk.injEq] at e
             exact e.1.symm)
          | (obtain ⟨_, -, hm⟩ := (bind_eq_ok _ _ _).mp hm
             have e := Result.ok_injective hm
             simp only [Prod.mk.injEq] at e
             exact e.1.symm)
      · have e := Result.ok_injective hfold
        simp only [Prod.mk.injEq] at e
        exact e.1.symm
    · intro hfold
      have e := Result.ok_injective hfold
      simp only [Prod.mk.injEq] at e
      exact e.1.symm
  subst p1
  cases fold
  swap
  · obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
    have e := Result.ok_injective h
    simp at e
  obtain ⟨exc, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨n, hn, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨⟨f, ar1⟩, hf, h⟩ := (bind_eq_ok _ _ _).mp h
  try dsimp only at h
  obtain ⟨code, hcode, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨⟨c, ar2⟩, hc, h⟩ := (bind_eq_ok _ _ _).mp h
  try dsimp only at h
  obtain ⟨⟨r, p2⟩, hps, h⟩ := (bind_eq_ok _ _ _).mp h
  try dsimp only at h
  obtain ⟨cf, hcf, h⟩ := (bind_eq_ok _ _ _).mp h
  rcases branch_cases hcf with ⟨val, rfl, rfl⟩ | ⟨e, rfl, rfl⟩
  swap
  · try dsimp only at h
    obtain ⟨r1, hr, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨c', rfl⟩ := residual_err hr
    have e := Result.ok_injective h
    simp at e
  try dsimp only at h
  obtain ⟨psteps, pidx, pends, -⟩ := push_step_ok hps
  obtain ⟨p3, hp3, h⟩ := (bind_eq_ok _ _ _).mp h
  have p3eq : p3.steps = p2.steps ∧ p3.ends = p2.ends ∧ p3.cut_of = p2.cut_of := by
    split at hp3
    · obtain ⟨_, -, hp3⟩ := (bind_eq_ok _ _ _).mp hp3
      cases Result.ok_injective hp3
      exact ⟨rfl, rfl, rfl⟩
    · cases Result.ok_injective hp3
      exact ⟨rfl, rfl, rfl⟩
  obtain ⟨⟨p4, first1⟩, hl, h⟩ := (bind_eq_ok _ _ _).mp h
  try dsimp only at h
  have at2 : p2.steps.val[val.val]? = some ⟨.Branch c opt_verify.seg.NONE opt_verify.seg.NONE,
      alloc.vec.Vec.new opt_verify.seg.Write, opt_verify.seg.NONE, opt_verify.seg.NONE,
      opt_verify.seg.NONE⟩ := by
    rw [psteps, pidx]; simp
  obtain ⟨st4, at4, k4⟩ := link_kind hl val.val _ (by rw [p3eq.1]; exact at2)
  have ends4 : p4.ends = p.ends := by rw [link_ends hl, p3eq.2.1, pends]
  have cut4 : p4.cut_of = p.cut_of := by rw [link_cut_of hl, p3eq.2.2, push_step_cut_of hps]
  obtain ⟨c1, hbc, h⟩ := (bind_eq_ok _ _ _).mp h
  rw [cut_of_congr cut4] at hbc
  refine ⟨tp, htp, tpne, n, f, ar1, code, c, hn, hf, hcode, ?_⟩
  split at h
  · -- a cut label: `then` is the segment end `Edge L`
    rename_i hbt
    have hc1 : c1 ≠ opt_verify.seg.NONE := by simpa using hbt
    obtain ⟨⟨mf2, handler_jcc⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
    simp only [uncurry_apply_pair] at h
    by_cases hhj : handler_jcc = true
    · rw [if_pos hhj] at h
      obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨vc, -, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨⟨r1, p5⟩, hps1, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨cf1, hcf1, h⟩ := (bind_eq_ok _ _ _).mp h
      rcases branch_cases hcf1 with ⟨val1, rfl, rfl⟩ | ⟨e1, rfl, rfl⟩
      swap
      · obtain ⟨r2, hr2, h⟩ := (bind_eq_ok _ _ _).mp h
        obtain ⟨c', rfl⟩ := residual_err hr2
        have e := Result.ok_injective h
        simp at e
      obtain ⟨p5steps, p5idx, p5ends, -⟩ := push_step_ok hps1
      have at5 := push_step_prefix hps1 val.val st4 at4
      have at5_c : p5.steps.val[val1.val]? = some ⟨.Float, vc, opt_verify.seg.NONE, opt_verify.seg.NONE,
          opt_verify.seg.NONE⟩ := by
        rw [p5steps, p5idx]; simp
      have hne_bc : val1.val ≠ val.val := by
        have hlt_b : val.val < p4.steps.val.length := (List.getElem?_eq_some_iff.mp at4).1
        rw [p5idx]; omega
      obtain ⟨⟨r2, p6⟩, hpe, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨cf2, hcf2, h⟩ := (bind_eq_ok _ _ _).mp h
      rcases branch_cases hcf2 with ⟨val2, rfl, rfl⟩ | ⟨e2, rfl, rfl⟩
      swap
      · obtain ⟨r3, hr3, h⟩ := (bind_eq_ok _ _ _).mp h
        obtain ⟨c', rfl⟩ := residual_err hr3
        have e := Result.ok_injective h
        simp at e
      have hpe' := push_edge_ok_end hpe
      have at6_b := push_end_prefix hpe' val.val st4 at5
      have at6_c := push_end_prefix hpe' val1.val
        ⟨.Float, vc, opt_verify.seg.NONE, opt_verify.seg.NONE, opt_verify.seg.NONE⟩ at5_c
      have ends6 : p6.ends.val = p.ends.val ++ [(val2, .Edge c1 (alloc.vec.Vec.new Std.U32))] := by
        rcases push_end_ok hpe' with ⟨i, hi, e6⟩ | ⟨c', hc'⟩
        · cases hi
          rw [e6, p5ends, ends4]
        · cases hc'
      obtain ⟨i2, hi2, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨⟨ssc, backc⟩, hmc, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨i3, hi3, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨⟨ss1, back1⟩, hm1, h⟩ := (bind_eq_ok _ _ _).mp h
      have ci2 : i2.val = val1.val := by
        simp only [lift] at hi2
        rw [← Result.ok_injective hi2]
        exact UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by scalar_tac)
      have ci3 : i3.val = val.val := by
        simp only [lift] at hi3
        rw [← Result.ok_injective hi3]
        exact UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by scalar_tac)
      obtain ⟨hic, hsetc⟩ := vec_index_mut_ok hmc
      obtain ⟨hic', hssc⟩ := vec_index_mut_val hmc
      obtain ⟨hi1', hset1⟩ := vec_index_mut_ok hm1
      obtain ⟨hi1'', hss1⟩ := vec_index_mut_val hm1
      have hsetc' := hsetc { ssc with next := val2 }
      simp only at hsetc'
      have hssc_eq : ssc = ⟨.Float, vc, opt_verify.seg.NONE, opt_verify.seg.NONE, opt_verify.seg.NONE⟩ := by
        have e := (List.getElem?_eq_getElem hic').trans (congrArg some hssc.symm)
        rw [ci2, at6_c] at e
        exact (Option.some.inj e).symm
      have hss1_eq : ss1 = st4 := by
        have e := (List.getElem?_eq_getElem hi1'').trans (congrArg some hss1.symm)
        rw [hsetc', ci3, List.getElem?_set_ne (by rw [ci2]; exact hne_bc), at6_b] at e
        exact (Option.some.inj e).symm
      obtain ⟨sk, hsk, h⟩ := (bind_eq_ok _ _ _).mp h
      have skc : ∃ el, sk = .Branch c val1 el := by
        rw [hss1_eq, k4] at hsk
        simp only at hsk
        exact ⟨_, (Result.ok_injective hsk).symm⟩
      obtain ⟨i4, hi4, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨v, -, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨sub1, hsub1, h⟩ := (bind_eq_ok _ _ _).mp h
      have e := Result.ok_injective h
      simp only [Prod.mk.injEq] at e
      obtain ⟨-, rfl, rfl, -, -, rfl⟩ := e
      have hset1' := hset1 { ss1 with kind := sk }
      simp only at hset1'
      obtain ⟨el, rfl⟩ := skc
      have kb : KindAt { p6 with steps := back1 { ss1 with kind := .Branch c val1 el } } val.val
          (fun k => ∃ el', k = .Branch c val1 el') := by
        refine ⟨{ ss1 with kind := .Branch c val1 el }, ?_, el, rfl⟩
        show (back1 { ss1 with kind := .Branch c val1 el }).val[val.val]? = _
        rw [hset1', ← ci3]
        simp [hi1']
      have kc : KindAt { p6 with steps := back1 { ss1 with kind := .Branch c val1 el } } val1.val
          (fun k => k = .Float) := by
        refine ⟨{ ssc with next := val2 }, ?_, by rw [hssc_eq]⟩
        show (back1 { ss1 with kind := .Branch c val1 el }).val[val1.val]? = _
        rw [hset1', List.getElem?_set_ne (by rw [ci3]; exact hne_bc.symm), hsetc', ← ci2]
        simp [hic]
      refine ⟨hc, val, ?_, ?_, .inr ⟨c1, hbc, hc1, val2, ends6, .inr ⟨val1, kb, kc⟩⟩⟩
      · obtain ⟨st, hst, el', hk⟩ := kb
        exact ⟨st, hst, val1, el', hk⟩
      · refine ⟨(mach_verify.segprod.Task.mk i4 s mach_verify.segprod.NOPOS v val false), ?_, add1_val hi4, rfl, rfl, rfl⟩
        rw [vec_push_val hsub1]; exact List.mem_append_right _ (List.mem_singleton_self _)
    · rw [if_neg hhj] at h
      obtain ⟨⟨r1, p5⟩, hpe, h⟩ := (bind_eq_ok _ _ _).mp h
      try dsimp only at h
      obtain ⟨cf1, hcf1, h⟩ := (bind_eq_ok _ _ _).mp h
      rcases branch_cases hcf1 with ⟨val1, rfl, rfl⟩ | ⟨e, rfl, rfl⟩
      swap
      · try dsimp only at h
        obtain ⟨r2, hr, h⟩ := (bind_eq_ok _ _ _).mp h
        obtain ⟨c', rfl⟩ := residual_err hr
        have e := Result.ok_injective h
        simp at e
      try dsimp only at h
      have hpe' := push_edge_ok_end hpe
      have at5 := push_end_prefix hpe' val.val st4 at4
      have ends5 : p5.ends.val = p.ends.val ++ [(val1, .Edge c1 (alloc.vec.Vec.new Std.U32))] := by
        rcases push_end_ok hpe' with ⟨i, hi, e5⟩ | ⟨c', hc'⟩
        · cases hi
          rw [e5, ends4]
        · cases hc'
      obtain ⟨i1, hi1, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨⟨ss, back⟩, hm, h⟩ := (bind_eq_ok _ _ _).mp h
      try dsimp only at h
      have ci1 : i1.val = val.val := by
        have e1 : UScalar.cast .Usize val = i1 := by
          first | exact Result.ok_injective hi1 | (simp only [lift] at hi1; exact Result.ok_injective hi1)
        rw [← e1]; exact UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by scalar_tac)
      obtain ⟨hi, hset⟩ := vec_index_mut_ok hm
      obtain ⟨hi', hss⟩ := vec_index_mut_val hm
      have hss' : ss = p5.steps.val[i1.val]'hi' := hss
      have sseq : ss = st4 := by
        have e5 : p5.steps.val[i1.val]? = some ss := by
          rw [List.getElem?_eq_getElem hi', hss']
        rw [ci1, at5] at e5
        exact (Option.some.inj e5).symm
      obtain ⟨sk, hsk, h⟩ := (bind_eq_ok _ _ _).mp h
      have skc : ∃ el, sk = .Branch c val1 el := by
        rw [sseq, k4] at hsk
        simp only at hsk
        exact ⟨_, (Result.ok_injective hsk).symm⟩
      obtain ⟨i2, hi2, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨v, -, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨sub1, hsub1, h⟩ := (bind_eq_ok _ _ _).mp h
      have e := Result.ok_injective h
      simp only [Prod.mk.injEq] at e
      obtain ⟨-, rfl, rfl, -, -, rfl⟩ := e
      have hset' := hset { ss with kind := sk }
      simp only at hset'
      obtain ⟨el, rfl⟩ := skc
      have kb : KindAt { p5 with steps := back { ss with kind := .Branch c val1 el } } val.val
          (fun k => ∃ el', k = .Branch c val1 el') := by
        refine ⟨{ ss with kind := .Branch c val1 el }, ?_, el, rfl⟩
        show (back { ss with kind := .Branch c val1 el }).val[val.val]? = _
        rw [hset', ← ci1]
        simp [hi]
      refine ⟨hc, val, ?_, ?_, .inr ⟨c1, hbc, hc1, val1, ends5, .inl kb⟩⟩
      · obtain ⟨st, hst, el', hk⟩ := kb
        exact ⟨st, hst, val1, el', hk⟩
      · refine ⟨(mach_verify.segprod.Task.mk i2 s mach_verify.segprod.NOPOS v val false), ?_, add1_val hi2, rfl, rfl, rfl⟩
        rw [vec_push_val hsub1]; exact List.mem_append_right _ (List.mem_singleton_self _)
  · -- a label that is not a cut: both arms are walks
    rename_i hbt
    have hbf : c1 = opt_verify.seg.NONE := UScalar.eq_of_val_eq (by simpa using hbt)
    subst hbf
    obtain ⟨v, -, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨sub1, hsub1, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨i1, hi1, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨sub2, hsub2, h⟩ := (bind_eq_ok _ _ _).mp h
    have e := Result.ok_injective h
    simp only [Prod.mk.injEq] at e
    obtain ⟨-, rfl, rfl, -, -, rfl⟩ := e
    have s2 := vec_push_val hsub2
    have s1 := vec_push_val hsub1
    refine ⟨hc, val, ⟨st4, at4, _, _, k4⟩, ?_, .inl ⟨hbc, ?_⟩⟩
    · refine ⟨(mach_verify.segprod.Task.mk i1 s mach_verify.segprod.NOPOS v val false), ?_, add1_val hi1, rfl, rfl, rfl⟩
      rw [s2]; exact List.mem_append_right _ (List.mem_singleton_self _)
    · refine ⟨(mach_verify.segprod.Task.mk tp s mach_verify.segprod.NOPOS v val true), ?_, rfl, rfl, rfl, rfl⟩
      rw [s2, s1]; simp

end BeamcProofs.RouteB.E2
