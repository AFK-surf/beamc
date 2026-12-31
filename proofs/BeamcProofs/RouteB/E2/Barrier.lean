import BeamcProofs.RouteB.E2.Control
import BeamcProofs.Opt.EscapeLoop

/-!
# E2 producer, runtime effects and calls: what `segprod.one_op` emits (L1; T7, T9, T13)

The producer half of the E2 lemmas for the barrier patterns (P1's rule 6 interface, 12-14 14:23):

* **T9 `CallRt Raise`**: the segment ends `Raise class reason`, `class` / `reason` the nodes of
  `in_reg` of the C ABI's second / third argument register (`ri.args[1]`, `ri.args[2]`: the row's
  argument positions, not fixed register numbers).
* **T9 `CallRt Send`**: one `Barrier B_SEND [] [pid, msg]` step, `pid` / `msg` read from
  `ri.args[1]` / `ri.args[2]` (`reg`), the writes `call_clobbers [cret]`.
* **T13 `CallRt BifCmp`** (BIFCMP-FLOAT-NOT-BARRIER): one `Barrier B_BIFCMP [exact] [a, b, e] []`
  step, the writes `call_clobbers_pinned_kept [cret]` with the first (`cret`) one's value replaced by the node
  `term_cmp_seg exact a b`, `exact ∈ {0, 1}` the constant the op before loads into `ri.args[3]`
  (`const_before`), `e` that register's node.
* **T8 `CallFunc` on the direct-BIF thunk** (`one_op_callBifDirect`, `call_bif_direct_ok`): one
  `Barrier B_CALL_BIF [m, f] args` step (`[m, f, 1]` if the function checks the call's exception itself, U1),
  `(m, f, n)` the `direct_bif_fun` entry of the key loaded
  into `ri.args[1]`, `args` the `n` nodes of argument registers `2 ..` with their arena chain (`BifArgs`). The
  `ApplyMfaPacked` + `CallInd` / `TailMfa` forms follow with P1's narrow-only ruling.
* **T7 `CallFunc f`** (a compiled function, no thunk): one `Barrier B_CALL_DIRECT [f] args` step,
  `args` the words of `f`'s parameter locations (`arg_words`), the writes `call_clobbers rets`,
  `rets` the registers of `f`'s results (`ret_regs`).
-/

open Aeneas Aeneas.Std Result

namespace BeamcProofs.RouteB.E2

open BeamcCore.CertCheck
open BeamcProofs.Ssa (bind_eq_ok)

theorem vidx_some {α} {v : alloc.vec.Vec α} {i : Std.Usize} {x : α}
    (h : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i = ok x) :
    v.val[i.val]? = some x := by
  obtain ⟨hi, rfl⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ h
  exact List.getElem?_eq_getElem hi

theorem uadd_val' {x y z : Std.Usize} (h : x + y = ok z) : z.val = x.val + y.val := by
  have e := UScalar.add_equiv x y
  rw [h] at e
  exact e.2.1

theorem two_val {T} {a b : T} {v : alloc.vec.Vec T} (h : mach_verify.segprod.two a b = ok v) :
    v.val = [a, b] := by
  unfold mach_verify.segprod.two at h
  obtain ⟨w, hw, h⟩ := (bind_eq_ok _ _ _).mp h
  rw [vec_push_val h, vec_push_val hw]
  rfl

/-- **A builtin barrier's immediates** (`bif_imm`, U1): the module and function atoms, then `1` if the function
checks the call's exception itself (`own`). -/
theorem bif_imm_val {m f : Std.U32} {own : Bool} {v : alloc.vec.Vec Std.U64}
    (h : mach_verify.segprod.bif_imm m f own = ok v) :
    v.val = [UScalar.cast .U64 m, UScalar.cast .U64 f] ++ (if own then [1#u64] else []) := by
  unfold mach_verify.segprod.bif_imm at h
  obtain ⟨i, hi, h1⟩ := (bind_eq_ok _ _ _).mp h
  obtain rfl := Result.ok_injective hi
  obtain ⟨i1, hi1, h2⟩ := (bind_eq_ok _ _ _).mp h1
  obtain rfl := Result.ok_injective hi1
  obtain ⟨w, hw, h3⟩ := (bind_eq_ok _ _ _).mp h2
  cases own with
  | true =>
    rw [if_pos rfl] at h3
    simp [vec_push_val h3, two_val hw]
  | false =>
    rw [if_neg Bool.false_ne_true] at h3
    obtain rfl := Result.ok_injective h3
    simp [two_val hw]

variable {p : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
  {sigs : Slice (Std.U32 × Std.U32)} {atoms : Slice String} {ar : BeamcCore.Opt.ssa_sym.sym.Arena}
  {pos : Std.Usize} {sp : Std.I64} {start : Std.Usize} {on_path : alloc.vec.Vec Std.U32}
  {first prev : Std.U32} {sub : alloc.vec.Vec mach_verify.segprod.Task}
  {o : mach_verify.segprod.Op} {p' : mach_verify.segprod.Prod}
  {ar' : BeamcCore.Opt.ssa_sym.sym.Arena} {sp' : Std.I64} {on' : alloc.vec.Vec Std.U32}
  {first' prev' : Std.U32} {sub' : alloc.vec.Vec mach_verify.segprod.Task}

/-! ## T9 -/

/-- **T9 `CallRt Raise`**: the segment ends `Raise class reason`. -/
theorem one_op_raise {k : Std.U32}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.CallRt .Raise k) pos sp start on_path
      first prev sub = ok (.Ok o, p', ar', sp', on', first', prev', sub')) :
    o = .Done ∧ sp' = sp ∧
    ∃ a1 a2 n1 n2 cls rsn ar1,
      p.ri.args.val[1]? = some a1 ∧ p.ri.args.val[2]? = some a2 ∧
      certcheck_mach.in_reg (UScalar.cast .U32 a1) = ok n1 ∧
      ssa_sym.sym.Arena.intern ar n1 = ok (cls, ar1) ∧
      certcheck_mach.in_reg (UScalar.cast .U32 a2) = ok n2 ∧
      ssa_sym.sym.Arena.intern ar1 n2 = ok (rsn, ar') ∧
      ∃ i, p'.ends.val = p.ends.val ++ [(i, .Raise cls rsn)] := by
  unfold mach_verify.segprod.one_op at h
  try dsimp only at h
  -- `raise_leaves`: the raise goes on to the propagation block (`ERR_RAISE_TAIL`)
  obtain ⟨rt, -, h⟩ := (bind_eq_ok _ _ _).mp h
  try dsimp only at h
  split at h
  swap
  · simp at h
  obtain ⟨a1, ha1, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨c1, hc1, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨n1, hn1, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨⟨cls, ar1⟩, hcls, h⟩ := (bind_eq_ok _ _ _).mp h
  try dsimp only at h
  obtain ⟨a2, ha2, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨c2, hc2, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨n2, hn2, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨⟨rsn, ar2⟩, hrsn, h⟩ := (bind_eq_ok _ _ _).mp h
  try dsimp only at h
  obtain ⟨h1, rfl, h3, -, h5⟩ := end_tail h
  have e1 : UScalar.cast .U32 a1 = c1 := by
    first | exact Result.ok_injective hc1 | (simp only [lift] at hc1; exact Result.ok_injective hc1)
  have e2 : UScalar.cast .U32 a2 = c2 := by
    first | exact Result.ok_injective hc2 | (simp only [lift] at hc2; exact Result.ok_injective hc2)
  subst e1 e2
  exact ⟨h1, h3, a1, a2, n1, n2, cls, rsn, ar1, vidx_some ha1, vidx_some ha2, hn1, hcls, hn2, hrsn,
    h5⟩

/-- **T9 `CallRt Send`**: one `Barrier B_SEND [] [pid, msg]` step with the clobbers of a call
returning in `cret`; the producer's state is otherwise unchanged. -/
theorem one_op_send {k : Std.U32}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.CallRt .Send k) pos sp start on_path
      first prev sub = ok (.Ok o, p', ar', sp', on', first', prev', sub')) :
    p' = p ∧ sp' = sp ∧
    ∃ a1 a2 pid msg ar1 ar2 args ws ar3 roots,
      p.ri.args.val[1]? = some a1 ∧ p.ri.args.val[2]? = some a2 ∧
      mach_verify.segprod.reg p ar a1 sp = ok (pid, ar1) ∧
      mach_verify.segprod.reg p ar1 a2 sp = ok (msg, ar2) ∧
      mach_verify.segprod.call_clobbers p ar2
        (Array.to_slice (Array.make 1#usize [UScalar.cast .U32 p.ri.cret])) = ok (ws, ar3) ∧
      mach_verify.segprod.call_roots p mf ar3 pos sp = ok (roots, ar') ∧
      args.val = [pid, msg] ∧
      o = .Step (.Barrier mach_verify.segprod.B_SEND (alloc.vec.Vec.new Std.U64) args roots) ws := by
  unfold mach_verify.segprod.one_op at h
  try dsimp only at h
  obtain ⟨a1, ha1, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨⟨pid, ar1⟩, hpid, h⟩ := (bind_eq_ok _ _ _).mp h
  try dsimp only at h
  obtain ⟨a2, ha2, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨⟨msg, ar2⟩, hmsg, h⟩ := (bind_eq_ok _ _ _).mp h
  try dsimp only at h
  obtain ⟨c, hc, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨sl, hsl, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨⟨ws, ar3⟩, hws, h⟩ := (bind_eq_ok _ _ _).mp h
  try dsimp only at h
  obtain ⟨⟨roots, ar4⟩, hroots, h⟩ := (bind_eq_ok _ _ _).mp h
  try dsimp only at h
  obtain ⟨v, hv, h⟩ := (bind_eq_ok _ _ _).mp h
  have e := Result.ok_injective h
  simp only [Prod.mk.injEq, core.result.Result.Ok.injEq] at e
  obtain ⟨rfl, rfl, rfl, rfl, -⟩ := e
  have ec : UScalar.cast .U32 p.ri.cret = c := by
    first | exact Result.ok_injective hc | (simp only [lift] at hc; exact Result.ok_injective hc)
  have es : Array.to_slice (Array.make 1#usize [c]) = sl := by
    first | exact Result.ok_injective hsl | (simp only [lift] at hsl; exact Result.ok_injective hsl)
  subst ec es
  exact ⟨rfl, rfl, a1, a2, pid, msg, ar1, ar2, v, ws, ar3, roots, vidx_some ha1, vidx_some ha2, hpid,
    hmsg, hws, hroots, two_val hv, rfl⟩

/-! ## T13 -/

/-- **T13 `CallRt BifCmp`** (BIFCMP-FLOAT-NOT-BARRIER): one `Barrier B_BIFCMP [exact] [a, b, e, sp] []`
step (`e` the node of `ri.args[3]`, the flag register; `sp` the stack pointer's node at the call,
`sp_node`, NONCOLLECT-FRAME-CARRY) whose writes are the clobbers of a call
returning in `cret` that keeps `heap` / `reds` (`call_clobbers_pinned_kept`, BIFCMP-ROW-TRUSTED 4), the first (`cret`'s) one carrying the node `term_cmp_seg exact a b`;
`exact ∈ {0, 1}` is the constant loaded into `ri.args[3]` before the op (`const_before`). -/
theorem one_op_bifCmp {k : Std.U32}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.CallRt .BifCmp k) pos sp start on_path
      first prev sub = ok (.Ok o, p', ar', sp', on', first', prev', sub')) :
    p' = p ∧ sp' = sp ∧
    ∃ a3 ex x y z a1 a2 ar1 ar2 ar3 ws ar4 n i4 ar5 q ws1 args v,
      p.ri.args.val[3]? = some a3 ∧ mach_verify.segprod.const_before mf pos a3 = ok (some ex) ∧
      p.ri.args.val[1]? = some a1 ∧ p.ri.args.val[2]? = some a2 ∧
      mach_verify.segprod.reg p ar a1 sp = ok (x, ar1) ∧
      mach_verify.segprod.reg p ar1 a2 sp = ok (y, ar2) ∧
      mach_verify.segprod.reg p ar2 a3 sp = ok (z, ar3) ∧
      mach_verify.segprod.call_clobbers_pinned_kept p ar3
        (Array.to_slice (Array.make 1#usize [UScalar.cast .U32 p.ri.cret])) = ok (ws, ar4) ∧
      ∃ e : Std.U32, ((e = 0#u32 ∧ ex = 0#u64) ∨ (e = 1#u32 ∧ ex = 1#u64)) ∧
      certcheck_mach.term_cmp_seg e x y = ok n ∧ ssa_sym.sym.Arena.intern ar4 n = ok (i4, ar5) ∧
      mach_verify.segprod.sp_node ar5 sp = ok (q, ar') ∧
      ∃ h0 : 0 < ws.val.length, ws1.val = ws.val.set 0 { ws.val[0] with val := i4 } ∧
      args.val = [x, y, z, q] ∧ v.val = [UScalar.cast .U64 e] ∧
      o = .Step (.Barrier mach_verify.segprod.B_BIFCMP v args (alloc.vec.Vec.new opt_verify.seg.Loc)) ws1 := by
  unfold mach_verify.segprod.one_op at h
  try dsimp only at h
  obtain ⟨a3, ha3, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨oex, hex, h⟩ := (bind_eq_ok _ _ _).mp h
  cases oex with
  | none =>
    have e := Result.ok_injective h
    simp at e
  | some ex =>
  try dsimp only at h
  split at h
  · 
    obtain ⟨a1, ha1, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨⟨x, ar1⟩, hx, h⟩ := (bind_eq_ok _ _ _).mp h
    try dsimp only at h
    obtain ⟨a2, ha2, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨⟨y, ar2⟩, hy, h⟩ := (bind_eq_ok _ _ _).mp h
    try dsimp only at h
    obtain ⟨⟨z, ar3⟩, hz, h⟩ := (bind_eq_ok _ _ _).mp h
    try dsimp only at h
    obtain ⟨c, hc, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨sl, hsl, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨⟨ws, ar4⟩, hws, h⟩ := (bind_eq_ok _ _ _).mp h
    try dsimp only at h
    obtain ⟨n, hn, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨⟨i4, ar5⟩, hi4, h⟩ := (bind_eq_ok _ _ _).mp h
    try dsimp only at h
    obtain ⟨⟨w, back⟩, hm, h⟩ := (bind_eq_ok _ _ _).mp h
    try dsimp only at h
    obtain ⟨g0, hg0, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨g1, hg1, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨g2, hg2, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨⟨q, ar6⟩, hq, h⟩ := (bind_eq_ok _ _ _).mp h
    try dsimp only at h
    obtain ⟨g3, hg3, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨i5, hi5, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨v, hv, h⟩ := (bind_eq_ok _ _ _).mp h
    try dsimp only at h
    have e := Result.ok_injective h
    simp only [Prod.mk.injEq, core.result.Result.Ok.injEq] at e
    obtain ⟨rfl, rfl, rfl, rfl, -⟩ := e
    have ec : UScalar.cast .U32 p.ri.cret = c := by
      first | exact Result.ok_injective hc | (simp only [lift] at hc; exact Result.ok_injective hc)
    have es : Array.to_slice (Array.make 1#usize [c]) = sl := by
      first | exact Result.ok_injective hsl | (simp only [lift] at hsl; exact Result.ok_injective hsl)
    have e5 : UScalar.cast .U64 0#u32 = i5 := by
      first | exact Result.ok_injective hi5 | (simp only [lift] at hi5; exact Result.ok_injective hi5)
    subst ec es e5
    obtain ⟨hi0, hset⟩ := vec_index_mut_ok hm
    obtain ⟨hi0', hw⟩ := vec_index_mut_val hm
    have hw' : w = ws.val[0]'hi0' := hw
    have hset' := hset { w with val := i4 }
    simp only at hset'
    have hargs : g3.val = [x, y, z, q] := by
      rw [vec_push_val hg3, vec_push_val hg2, vec_push_val hg1, vec_push_val hg0]; rfl
    refine ⟨rfl, rfl, a3, _, x, y, z, a1, a2, ar1, ar2, ar3, ws, ar4, n, i4, ar5, q, _, g3, v, vidx_some ha3, hex,
      vidx_some ha1, vidx_some ha2, hx, hy, hz, hws, 0#u32, .inl ⟨rfl, by first | rfl | assumption | simp_all⟩, hn, hi4, hq, hi0', ?_, hargs, (by unfold mach_verify.segprod.one at hv; rw [vec_push_val hv]; rfl), rfl⟩
    show (back { w with val := i4 }).val = _
    rw [hset', hw']
    rfl
  · 
    obtain ⟨a1, ha1, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨⟨x, ar1⟩, hx, h⟩ := (bind_eq_ok _ _ _).mp h
    try dsimp only at h
    obtain ⟨a2, ha2, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨⟨y, ar2⟩, hy, h⟩ := (bind_eq_ok _ _ _).mp h
    try dsimp only at h
    obtain ⟨⟨z, ar3⟩, hz, h⟩ := (bind_eq_ok _ _ _).mp h
    try dsimp only at h
    obtain ⟨c, hc, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨sl, hsl, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨⟨ws, ar4⟩, hws, h⟩ := (bind_eq_ok _ _ _).mp h
    try dsimp only at h
    obtain ⟨n, hn, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨⟨i4, ar5⟩, hi4, h⟩ := (bind_eq_ok _ _ _).mp h
    try dsimp only at h
    obtain ⟨⟨w, back⟩, hm, h⟩ := (bind_eq_ok _ _ _).mp h
    try dsimp only at h
    obtain ⟨g0, hg0, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨g1, hg1, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨g2, hg2, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨⟨q, ar6⟩, hq, h⟩ := (bind_eq_ok _ _ _).mp h
    try dsimp only at h
    obtain ⟨g3, hg3, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨i5, hi5, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨v, hv, h⟩ := (bind_eq_ok _ _ _).mp h
    try dsimp only at h
    have e := Result.ok_injective h
    simp only [Prod.mk.injEq, core.result.Result.Ok.injEq] at e
    obtain ⟨rfl, rfl, rfl, rfl, -⟩ := e
    have ec : UScalar.cast .U32 p.ri.cret = c := by
      first | exact Result.ok_injective hc | (simp only [lift] at hc; exact Result.ok_injective hc)
    have es : Array.to_slice (Array.make 1#usize [c]) = sl := by
      first | exact Result.ok_injective hsl | (simp only [lift] at hsl; exact Result.ok_injective hsl)
    have e5 : UScalar.cast .U64 1#u32 = i5 := by
      first | exact Result.ok_injective hi5 | (simp only [lift] at hi5; exact Result.ok_injective hi5)
    subst ec es e5
    obtain ⟨hi0, hset⟩ := vec_index_mut_ok hm
    obtain ⟨hi0', hw⟩ := vec_index_mut_val hm
    have hw' : w = ws.val[0]'hi0' := hw
    have hset' := hset { w with val := i4 }
    simp only at hset'
    have hargs : g3.val = [x, y, z, q] := by
      rw [vec_push_val hg3, vec_push_val hg2, vec_push_val hg1, vec_push_val hg0]; rfl
    refine ⟨rfl, rfl, a3, _, x, y, z, a1, a2, ar1, ar2, ar3, ws, ar4, n, i4, ar5, q, _, g3, v, vidx_some ha3, hex,
      vidx_some ha1, vidx_some ha2, hx, hy, hz, hws, 1#u32, .inr ⟨rfl, by first | rfl | assumption | simp_all⟩, hn, hi4, hq, hi0', ?_, hargs, (by unfold mach_verify.segprod.one at hv; rw [vec_push_val hv]; rfl), rfl⟩
    show (back { w with val := i4 }).val = _
    rw [hset', hw']
    rfl
  · have e := Result.ok_injective h
    simp at e

/-! ## T7 -/

theorem one_val {T} {a : T} {v : alloc.vec.Vec T} (h : mach_verify.segprod.one a = ok v) :
    v.val = [a] := by
  unfold mach_verify.segprod.one at h
  first
  | exact vec_push_val h
  | (obtain ⟨w, hw, h⟩ := (bind_eq_ok _ _ _).mp h
     cases Result.ok_injective h
     exact vec_push_val hw)

theorem u32_max_sub {k t : Std.U32} (h : core.num.U32.MAX - k = ok t) : t.val + k.val = 4294967295 := by
  have e := UScalar.sub_equiv core.num.U32.MAX k
  rw [h] at e
  have hm : core.num.U32.MAX.val = 4294967295 := by
    first | rfl | decide | (simp [core.num.U32.MAX]; rfl) | simp [core.num.U32.MAX, U32.max, U32.rMax]
  have e2 := e.2.1
  have e1 := e.1
  omega

/-- **`direct_imm`**, the immediate of a direct call's barrier (U1-EXC-KEY): `[func]`, or `[func, 1]`
when the call checks for its exception itself. -/
theorem direct_imm_val {func : Std.U32} {own : Bool} {v : alloc.vec.Vec Std.U64}
    (h : mach_verify.segprod.direct_imm func own = ok v) :
    v.val = [UScalar.cast .U64 func] ++ (if own then [1#u64] else []) := by
  unfold mach_verify.segprod.direct_imm at h
  obtain ⟨i, hi, h1⟩ := (bind_eq_ok _ _ _).mp h
  obtain rfl := Result.ok_injective hi
  obtain ⟨w, hw, h2⟩ := (bind_eq_ok _ _ _).mp h1
  cases own with
  | true =>
    rw [if_pos rfl] at h2
    simp [vec_push_val h2, one_val hw]
  | false =>
    rw [if_neg Bool.false_ne_true] at h2
    obtain rfl := Result.ok_injective h2
    simp [one_val hw]

/-- **T7 `CallFunc f`**, `f` a compiled function (below the native-thunk ids `0xFFFF_FF00..`): one
`Barrier B_CALL_DIRECT (direct_imm f own) args` step, `own` whether the function checks the call's exception itself
(`own_check`, U1; `direct_imm_val`: `[f]`, or `[f, 1]`), `args` the words of `f`'s parameter locations
(`arg_words` for `sigs[f].1`), the writes the clobbers of a call returning in `f`'s result
registers (`ret_regs` for `sigs[f].2`). -/
theorem one_op_callFunc {func k : Std.U32} (direct : func.val < 4294967040)
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.CallFunc func k) pos sp start on_path
      first prev sub = ok (.Ok o, p', ar', sp', on', first', prev', sub')) :
    p' = p ∧ sp' = sp ∧ ∃ np nr, sigs.val[func.val]? = some (np, nr) ∧
      ∃ args ar1, mach_verify.segprod.arg_words p ar np sp = ok (.Ok args, ar1) ∧
      ∃ rets, mach_verify.segprod.ret_regs p nr = ok (.Ok rets) ∧
      ∃ ws ar2 roots imm, mach_verify.segprod.call_clobbers p ar1 (alloc.vec.Vec.deref rets) = ok (ws, ar2) ∧
        mach_verify.segprod.call_roots p mf ar2 pos sp = ok (roots, ar') ∧
        (∃ own, mach_verify.segprod.own_check p mf pos = ok own ∧ mach_verify.segprod.direct_imm func own = ok imm) ∧
        o = .Step (.Barrier mach_verify.segprod.B_CALL_DIRECT imm args roots) ws := by
  unfold mach_verify.segprod.one_op at h
  try dsimp only at h
  obtain ⟨t1, ht1, h⟩ := (bind_eq_ok _ _ _).mp h
  have v1 := u32_max_sub (by unfold mach_verify.segprod.THUNK_CALL_BIF_DIRECT at ht1; exact ht1)
  by_cases e : func = t1
  · rw [if_pos e] at h
    exfalso
    have := congrArg UScalar.val e
    try simp at v1
    scalar_tac
  rw [if_neg e] at h
  obtain ⟨t2, ht2, h⟩ := (bind_eq_ok _ _ _).mp h
  have v2 := u32_max_sub (by unfold mach_verify.segprod.THUNK_APPLY_MFA_PACKED at ht2; exact ht2)
  by_cases e : func = t2
  · rw [if_pos e] at h
    exfalso
    have := congrArg UScalar.val e
    try simp at v2
    scalar_tac
  rw [if_neg e] at h
  split at h
  · exfalso
    scalar_tac
  obtain ⟨i2, hi2, h⟩ := (bind_eq_ok _ _ _).mp h
  split at h
  · have e := Result.ok_injective h
    simp at e
  obtain ⟨i4, hi4, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨⟨np, nr⟩, hp1, h⟩ := (bind_eq_ok _ _ _).mp h
  try dsimp only at h
  obtain ⟨⟨r, ar1⟩, haw, h⟩ := (bind_eq_ok _ _ _).mp h
  try dsimp only at h
  obtain ⟨cf, hcf, h⟩ := (bind_eq_ok _ _ _).mp h
  rcases branch_cases hcf with ⟨args, rfl, rfl⟩ | ⟨c, rfl, rfl⟩
  swap
  · try dsimp only at h
    obtain ⟨r1, hr, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨c', rfl⟩ := residual_err hr
    have e := Result.ok_injective h
    simp at e
  try dsimp only at h
  obtain ⟨r1, hrr, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨cf1, hcf1, h⟩ := (bind_eq_ok _ _ _).mp h
  rcases branch_cases hcf1 with ⟨rets, rfl, rfl⟩ | ⟨c, rfl, rfl⟩
  swap
  · try dsimp only at h
    obtain ⟨r2, hr, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨c', rfl⟩ := residual_err hr
    have e := Result.ok_injective h
    simp at e
  try dsimp only at h
  obtain ⟨⟨ws, ar2⟩, hws, h⟩ := (bind_eq_ok _ _ _).mp h
  try dsimp only at h
  obtain ⟨⟨roots, ar3⟩, hroots, h⟩ := (bind_eq_ok _ _ _).mp h
  try dsimp only at h
  obtain ⟨own, hown, himm⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨imm, hdimm, h⟩ := (bind_eq_ok _ _ _).mp himm
  have e := Result.ok_injective h
  simp only [Prod.mk.injEq, core.result.Result.Ok.injEq] at e
  obtain ⟨rfl, rfl, rfl, rfl, -⟩ := e
  have e4 : UScalar.cast .Usize func = i4 := by
    first | exact Result.ok_injective hi4 | (simp only [lift] at hi4; exact Result.ok_injective hi4)
  have hv4 : i4.val = func.val := by
    rw [← e4]; exact UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by scalar_tac)
  obtain ⟨hlt, hx⟩ := sidx_ok hp1
  refine ⟨rfl, rfl, np, nr, ?_, args, ar1, haw, rets, hrr, ws, ar2, roots, imm, hws, hroots, ⟨own, hown, hdimm⟩,
    rfl⟩
  rw [← hv4, List.getElem?_eq_getElem hlt, hx]

/-! ## T8: `call_bif_direct` -/

/-- **The arguments of a direct BIF call, with their arena chain**: `arenas` runs from `ar` to `ar'`,
and argument `j` is the node `reg` interns for argument register `2 + j` from arena `j` to arena
`j + 1`. -/
def BifArgs (p : mach_verify.segprod.Prod) (s : Std.I64) (ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena)
    (args : List Std.U32) : Prop :=
  ∃ arenas : List BeamcCore.Opt.ssa_sym.sym.Arena, arenas.length = args.length + 1 ∧
    arenas[0]? = some ar ∧ arenas[args.length]? = some ar' ∧
    ∀ j (hj : j < args.length), ∃ ra a b, p.ri.args.val[2 + j]? = some ra ∧ arenas[j]? = some a ∧
      arenas[j + 1]? = some b ∧ mach_verify.segprod.reg p a ra s = ok (args[j], b)

/-- The argument loop of `call_bif_direct`: `n` arguments, argument `j` from register `2 + j`,
the arena threaded from `ar` to `ar'`. -/
theorem call_bif_direct_loop_ok {p : mach_verify.segprod.Prod} {s : Std.I64} {n : Std.U8}
    {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena} {args : alloc.vec.Vec Std.U32}
    (h : mach_verify.segprod.call_bif_direct_loop p.ri.pool p.ri.falloc p.ri.args p.ri.rets
      p.ri.s0 p.ri.s1 p.ri.sp p.ri.ctx p.ri.reds p.ri.heap p.ri.cret p.ri.fs0 p.ri.fs1 p.label_pos p.cut_of p.frame p.steps p.ends
      p.resolved p.resolver_pos p.last_callind p.exc_branches ar s n (alloc.vec.Vec.new Std.U32) 0#usize = ok (ar', args)) :
    args.val.length = n.val ∧ BifArgs p s ar ar' args.val := by
  unfold mach_verify.segprod.call_bif_direct_loop at h
  refine BeamcProofs.Opt.Escape.loop_success _
    (fun (z : BeamcCore.Opt.ssa_sym.sym.Arena × alloc.vec.Vec Std.U32 × Std.Usize) =>
      z.2.1.val.length = z.2.2.val ∧ z.2.2.val ≤ n.val ∧ BifArgs p s ar z.1 z.2.1.val)
    (fun (y : BeamcCore.Opt.ssa_sym.sym.Arena × alloc.vec.Vec Std.U32) =>
      y.2.val.length = n.val ∧ BifArgs p s ar y.1 y.2.val) ?_ ?_ _ _ ?_ h
  · rintro ⟨a1, args1, j1⟩ ⟨a2, args2, j2⟩ ⟨hlen, hle, arenas, alen, a0, alast, hall⟩ step
    dsimp only at hlen hle alen a0 alast hall ⊢
    unfold mach_verify.segprod.call_bif_direct_loop.body at step
    obtain ⟨i7, hi7, step⟩ := (bind_eq_ok _ _ _).mp step
    have e7 : UScalar.cast .Usize n = i7 := by
      first | exact Result.ok_injective hi7 | (simp only [lift] at hi7; exact Result.ok_injective hi7)
    have v7 : i7.val = n.val := by rw [← e7]; exact UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by scalar_tac)
    split at step
    · rename_i hlt
      obtain ⟨i8, hi8, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨i9, hi9, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨⟨x, a3⟩, hx, step⟩ := (bind_eq_ok _ _ _).mp step
      try dsimp only at step
      obtain ⟨args3, hargs3, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨j3, hj3, step⟩ := (bind_eq_ok _ _ _).mp step
      have e := Result.ok_injective step
      simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
      obtain ⟨rfl, rfl, rfl⟩ := e
      have v8 : i8.val = 2 + j1.val := by have := uadd_val' hi8; simpa using this
      have v3 := add1_val hj3
      have av := vec_push_val hargs3
      have jl : j1.val < n.val := by
        have : j1.val < i7.val := by first | exact hlt | exact UScalar.lt_equiv.mp hlt | simpa using hlt
        omega
      refine ⟨by rw [av, v3]; simp [hlen], by omega, arenas ++ [a3], ?_, ?_, ?_, ?_⟩
      · rw [av]; simp [alen]
      · rw [List.getElem?_append_left (by omega)]; exact a0
      · rw [av, List.getElem?_append_right (by simp; omega)]; simp [alen]
      · intro j hj
        rw [av] at hj
        simp only [List.length_append, List.length_singleton] at hj
        by_cases ej : j = args1.val.length
        · subst ej
          refine ⟨i9, a1, a3, ?_, ?_, ?_, ?_⟩
          · rw [hlen, ← v8]; exact vidx_some hi9
          · rw [List.getElem?_append_left (by omega)]; exact alast
          · rw [List.getElem?_append_right (by omega)]; simp [alen]
          · have hx' : mach_verify.segprod.reg p a1 i9 s = ok (x, a3) := hx
            simp only [av, List.getElem_append_right (Nat.le_refl _), Nat.sub_self,
              List.getElem_singleton]
            exact hx'
        · have hj' : j < args1.val.length := by omega
          obtain ⟨ra, a, b, hra, ha, hb, hr⟩ := hall j hj'
          refine ⟨ra, a, b, hra, ?_, ?_, ?_⟩
          · rw [List.getElem?_append_left (by omega)]; exact ha
          · rw [List.getElem?_append_left (by omega)]; exact hb
          · simp only [av, List.getElem_append_left hj']
            exact hr
    · simp at step
  · rintro ⟨a1, args1, j1⟩ ⟨a2, args2⟩ ⟨hlen, hle, hargs⟩ step
    dsimp only at hlen hle hargs ⊢
    unfold mach_verify.segprod.call_bif_direct_loop.body at step
    obtain ⟨i7, hi7, step⟩ := (bind_eq_ok _ _ _).mp step
    have e7 : UScalar.cast .Usize n = i7 := by
      first | exact Result.ok_injective hi7 | (simp only [lift] at hi7; exact Result.ok_injective hi7)
    have v7 : i7.val = n.val := by rw [← e7]; exact UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by scalar_tac)
    split at step
    · obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨⟨_, _⟩, _, step⟩ := (bind_eq_ok _ _ _).mp step
      try dsimp only at step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      cases Result.ok_injective step
    · rename_i hge
      have e := Result.ok_injective step
      simp only [ControlFlow.done.injEq, Prod.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      have : n.val ≤ j1.val := by
        have : ¬ j1.val < i7.val := by first | exact hge | simpa using hge
        omega
      exact ⟨by omega, hargs⟩
  · exact ⟨rfl, by simp, [ar], rfl, rfl, rfl, fun j hj => by simp at hj⟩

/-- **The key's bound**: an accepted direct-BIF call loads a key below `2 ^ 32`, so the `U32` the producer looks up is
the `U64` the machine reads (BIF-KEY). `const_before` is a function, so this `k` is `call_bif_direct_ok`'s. -/
theorem call_bif_direct_key {p : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {atoms : Slice String} {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena} {pos : Std.Usize}
    {s : Std.I64} {o : mach_verify.segprod.Op}
    (h : mach_verify.segprod.call_bif_direct p mf atoms ar pos s = ok (.Ok o, ar')) :
    ∃ a1 k, p.ri.args.val[1]? = some a1 ∧ mach_verify.segprod.const_before mf pos a1 = ok (some k) ∧
      k.val < 2 ^ 32 := by
  unfold mach_verify.segprod.call_bif_direct at h
  obtain ⟨a1, ha1, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨ok1, hk, h⟩ := (bind_eq_ok _ _ _).mp h
  cases ok1 with
  | none =>
    have e := Result.ok_injective h
    simp at e
  | some k =>
  try dsimp only at h
  obtain ⟨top, htop, h⟩ := (bind_eq_ok _ _ _).mp h
  split at h
  · have e := Result.ok_injective h
    simp at e
  rename_i hle
  refine ⟨a1, k, vidx_some ha1, hk, ?_⟩
  have e1 : UScalar.cast .U64 core.num.U32.MAX = top := by
    first | exact Result.ok_injective htop | (simp only [lift] at htop; exact Result.ok_injective htop)
  have m1 : core.num.U32.MAX.val = 2 ^ 32 - 1 := by
    unfold core.num.U32.MAX
    rfl
  have v1 : top.val = core.num.U32.MAX.val := by
    rw [← e1]; exact UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by scalar_tac)
  have hl' : ¬ top.val < k.val := by first | exact hle | simpa using hle
  omega

/-- **The atom table's bound**: `direct_bif_fun` answers only when every atom index is below `NONE` (BIF-KEY). -/
theorem direct_bif_fun_atoms {atoms : Slice String} {key : Std.U32} {r : Std.U32 × Std.U32 × Std.U8}
    (h : mach_verify.segprod.direct_bif_fun atoms key = ok (.Ok r)) :
    atoms.val.length ≤ opt_verify.seg.NONE.val := by
  unfold mach_verify.segprod.direct_bif_fun at h
  try dsimp only at h
  obtain ⟨top, htop, h⟩ := (bind_eq_ok _ _ _).mp h
  split at h
  · have e := Result.ok_injective h
    simp at e
  rename_i hle
  have e1 : UScalar.cast .Usize opt_verify.seg.NONE = top := by
    first | exact Result.ok_injective htop | (simp only [lift] at htop; exact Result.ok_injective htop)
  have v1 : top.val = opt_verify.seg.NONE.val := by
    rw [← e1]; exact UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by scalar_tac)
  have hl' : ¬ top.val < (Slice.len atoms).val := by first | exact hle | simpa using hle
  have : (Slice.len atoms).val = atoms.val.length := by simp [Slice.len]
  omega

/-- **A direct call the producer accepts is of an admitted builtin** (`admitted_builtin`, `ERR_DIRECT_BIF_ADMIT`).
`const_before` and `direct_bif_fun` are functions, so `(m, f, n)` is `call_bif_direct_ok`'s. -/
theorem call_bif_direct_admitted {p : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {atoms : Slice String} {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena} {pos : Std.Usize}
    {s : Std.I64} {o : mach_verify.segprod.Op}
    (h : mach_verify.segprod.call_bif_direct p mf atoms ar pos s = ok (.Ok o, ar')) :
    ∃ a1 k m f n, p.ri.args.val[1]? = some a1 ∧ mach_verify.segprod.const_before mf pos a1 = ok (some k) ∧
      mach_verify.segprod.direct_bif_fun atoms (UScalar.cast .U32 k) = ok (.Ok (m, f, n)) ∧
      mach_verify.segprod.admitted_builtin atoms m f (UScalar.cast .U32 n) = ok true := by
  unfold mach_verify.segprod.call_bif_direct at h
  obtain ⟨a1, ha1, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨ok1, hk, h⟩ := (bind_eq_ok _ _ _).mp h
  cases ok1 with
  | none =>
    have e := Result.ok_injective h
    simp at e
  | some k =>
  try dsimp only at h
  obtain ⟨top, htop, h⟩ := (bind_eq_ok _ _ _).mp h
  split at h
  · have e := Result.ok_injective h
    simp at e
  obtain ⟨key, hkey, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨r, hr, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨cf, hcf, h⟩ := (bind_eq_ok _ _ _).mp h
  rcases branch_cases hcf with ⟨⟨m, f, n⟩, rfl, rfl⟩ | ⟨c, rfl, rfl⟩
  swap
  · try dsimp only at h
    obtain ⟨r1, hr1, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨c', rfl⟩ := residual_err hr1
    have e := Result.ok_injective h
    simp at e
  try dsimp only at h
  obtain ⟨n1, hn1, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨b, hb, h⟩ := (bind_eq_ok _ _ _).mp h
  split at h
  swap
  · have e := Result.ok_injective h
    simp at e
  rename_i hadm
  have ekey : UScalar.cast .U32 k = key := by
    first | exact Result.ok_injective hkey | (simp only [lift] at hkey; exact Result.ok_injective hkey)
  have en : UScalar.cast .U32 n = n1 := by
    first | exact Result.ok_injective hn1 | (simp only [lift] at hn1; exact Result.ok_injective hn1)
  exact ⟨a1, k, m, f, n, vidx_some ha1, hk, by rw [ekey]; exact hr, by rw [en, hb, hadm]⟩

/-- **T8 `call_bif_direct`**: the key is the constant loaded into `ri.args[1]` before the call
(`const_before`), `direct_bif_fun` maps it to `(m, f, n)`, and the step is one
`Barrier B_CALL_BIF (bif_imm m f own) args`, `own` whether the function checks the call's exception itself
(`own_check`, U1; `bif_imm_val`: `[m, f]`, or `[m, f, 1]`), with `args` the `n` nodes read from argument registers
`2 .. 2 + n` with their arena chain from `ar` (`BifArgs`) and the clobbers of a call returning in `cret`. -/
theorem call_bif_direct_ok {p : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {atoms : Slice String} {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena} {pos : Std.Usize}
    {s : Std.I64} {o : mach_verify.segprod.Op}
    (h : mach_verify.segprod.call_bif_direct p mf atoms ar pos s = ok (.Ok o, ar')) :
    ∃ a1 k, p.ri.args.val[1]? = some a1 ∧ mach_verify.segprod.const_before mf pos a1 = ok (some k) ∧
    ∃ m f n, mach_verify.segprod.direct_bif_fun atoms (UScalar.cast .U32 k) = ok (.Ok (m, f, n)) ∧
    2 + n.val ≤ p.ri.args.val.length ∧
    ∃ args ar1, args.val.length = n.val ∧ BifArgs p s ar ar1 args.val ∧
    ∃ ws ar2 roots imm, mach_verify.segprod.call_clobbers p ar1
        (Array.to_slice (Array.make 1#usize [UScalar.cast .U32 p.ri.cret])) = ok (ws, ar2) ∧
      mach_verify.segprod.call_roots p mf ar2 pos s = ok (roots, ar') ∧
      (∃ own, mach_verify.segprod.own_check p mf pos = ok own ∧ mach_verify.segprod.bif_imm m f own = ok imm) ∧
      o = .Step (.Barrier mach_verify.segprod.B_CALL_BIF imm args roots) ws := by
  unfold mach_verify.segprod.call_bif_direct at h
  obtain ⟨a1, ha1, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨ok1, hk, h⟩ := (bind_eq_ok _ _ _).mp h
  cases ok1 with
  | none =>
    have e := Result.ok_injective h
    simp at e
  | some k =>
  try dsimp only at h
  obtain ⟨top, htop, h⟩ := (bind_eq_ok _ _ _).mp h
  split at h
  · have e := Result.ok_injective h
    simp at e
  obtain ⟨key, hkey, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨r, hr, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨cf, hcf, h⟩ := (bind_eq_ok _ _ _).mp h
  rcases branch_cases hcf with ⟨⟨m, f, n⟩, rfl, rfl⟩ | ⟨c, rfl, rfl⟩
  swap
  · try dsimp only at h
    obtain ⟨r1, hr1, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨c', rfl⟩ := residual_err hr1
    have e := Result.ok_injective h
    simp at e
  try dsimp only at h
  obtain ⟨n1, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨b, -, h⟩ := (bind_eq_ok _ _ _).mp h
  split at h
  swap
  · have e := Result.ok_injective h
    simp at e
  obtain ⟨i1, hi1, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨i2, hi2, h⟩ := (bind_eq_ok _ _ _).mp h
  split at h
  · have e := Result.ok_injective h
    simp at e
  rename_i hle
  have guard : 2 + n.val ≤ p.ri.args.val.length := by
    have e1 : UScalar.cast .Usize n = i1 := by
      first | exact Result.ok_injective hi1 | (simp only [lift] at hi1; exact Result.ok_injective hi1)
    have v1 : i1.val = n.val := by rw [← e1]; exact UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by scalar_tac)
    have v2 : i2.val = 2 + i1.val := by have := uadd_val' hi2; simpa using this
    have hl' : ¬ (alloc.vec.Vec.len p.ri.args).val < i2.val := by
      first | exact hle | simpa using hle
    have : (alloc.vec.Vec.len p.ri.args).val = p.ri.args.val.length := by simp [alloc.vec.Vec.len]
    omega
  obtain ⟨⟨ar1, args⟩, hl, h⟩ := (bind_eq_ok _ _ _).mp h
  try dsimp only at h
  obtain ⟨c, hc, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨sl, hsl, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨⟨ws, ar2⟩, hws, h⟩ := (bind_eq_ok _ _ _).mp h
  try dsimp only at h
  obtain ⟨⟨roots, ar3⟩, hroots, h⟩ := (bind_eq_ok _ _ _).mp h
  try dsimp only at h
  obtain ⟨own, hown, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨v, hv, h⟩ := (bind_eq_ok _ _ _).mp h
  have e := Result.ok_injective h
  simp only [Prod.mk.injEq, core.result.Result.Ok.injEq] at e
  obtain ⟨rfl, rfl⟩ := e
  have ekey : UScalar.cast .U32 k = key := by
    first | exact Result.ok_injective hkey | (simp only [lift] at hkey; exact Result.ok_injective hkey)
  have ec : UScalar.cast .U32 p.ri.cret = c := by
    first | exact Result.ok_injective hc | (simp only [lift] at hc; exact Result.ok_injective hc)
  have es : Array.to_slice (Array.make 1#usize [c]) = sl := by
    first | exact Result.ok_injective hsl | (simp only [lift] at hsl; exact Result.ok_injective hsl)
  subst ekey ec es
  obtain ⟨hlen, hall⟩ := call_bif_direct_loop_ok hl
  exact ⟨a1, k, vidx_some ha1, hk, m, f, n, hr, guard, args, ar1, hlen, hall, ws, ar2, roots, v, hws, hroots,
    ⟨own, hown, hv⟩, rfl⟩

/-- **T8, dispatch**: `CallFunc` on the direct-BIF thunk id is `call_bif_direct`'s step, the
producer otherwise unchanged. -/
theorem one_op_callBifDirect {func k : Std.U32}
    (hf : mach_verify.segprod.THUNK_CALL_BIF_DIRECT = ok func)
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.CallFunc func k) pos sp start on_path
      first prev sub = ok (.Ok o, p', ar', sp', on', first', prev', sub')) :
    p' = p ∧ sp' = sp ∧ mach_verify.segprod.call_bif_direct p mf atoms ar pos sp = ok (.Ok o, ar') := by
  unfold mach_verify.segprod.one_op at h
  try dsimp only at h
  obtain ⟨t1, ht1, h⟩ := (bind_eq_ok _ _ _).mp h
  rw [hf] at ht1
  cases Result.ok_injective ht1
  rw [if_pos rfl] at h
  obtain ⟨⟨r, ar1⟩, hc, h⟩ := (bind_eq_ok _ _ _).mp h
  try dsimp only at h
  have e := Result.ok_injective h
  simp only [Prod.mk.injEq] at e
  obtain ⟨rfl, rfl, rfl, rfl, -⟩ := e
  exact ⟨rfl, rfl, hc⟩

end BeamcProofs.RouteB.E2
