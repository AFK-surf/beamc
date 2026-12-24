import BeamcProofs.CertCheck.RegRoles
import BeamcProofs.RouteB.Checker.TypedOpsTrial
import BeamcProofs.SsaSym.SrcWalk

/-! # SRC-TYPED: the operations of the checked arena are on operands of their lanes (LV)

What `check_mach`'s last check (`certcheck_mach.rs` `typed_ops_ok`) gives when it passes, read off `= ok true`:
`typed_ops_ok_sound`, `SsaSym.TypedOps` of the final arena. The checker's lane codes are `laneCode`; its table
`op_lanes` is `opSig` on the codes it knows (`op_lanes_sound`), and `node_lane` is `laneOf` where it names a lane
(`node_lane_sound`). -/

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.RouteB.Checker.TypedOpsOk

open BeamcCore.CertCheck
open BeamcProofs.Ssa (bind_eq_ok vidx_ok)
open BeamcProofs.Opt.Escape (loop_success)
open BeamcProofs.CertCheck.RegRoles (add1 Node)
open BeamcProofs.SsaSym (TypedOps laneOf opSig LaneFits valTypeCode)
open BeamcProofs.SsaSym.Ext (absArena absNode OpFits typedOps_iff absArena_get cast_usize_val)

abbrev VT := BeamcCore.Opt.ssa.ValType

/-- The checker's code of a lane (`0`: none). -/
def laneCode : Option VT → Nat
  | none => 0
  | some t => valTypeCode t + 1

theorem lane_consts : certcheck_mach.LANE_NONE.val = 0 ∧ certcheck_mach.LANE_TERM.val = 1 ∧
    certcheck_mach.LANE_I64.val = 2 ∧ certcheck_mach.LANE_F64.val = 3 ∧ certcheck_mach.LANE_BOOL.val = 4 ∧
    certcheck_mach.LANE_RAW.val = 5 := by
  unfold certcheck_mach.LANE_NONE certcheck_mach.LANE_TERM certcheck_mach.LANE_I64 certcheck_mach.LANE_F64
    certcheck_mach.LANE_BOOL certcheck_mach.LANE_RAW
  decide

/-- Two lanes of one code, one of them known, fit. -/
theorem fits_of_code {t : VT} {l : Option VT} (h : laneCode l = laneCode (some t)) : LaneFits (some t) l := by
  cases l with
  | none => simp [laneCode] at h
  | some u => simpa [LaneFits, laneCode] using h

theorem type_lane_sound {t : VT} {c : Std.U8} (h : certcheck_mach.type_lane t = ok c) :
    c.val = laneCode (some t) := by
  obtain ⟨-, c1, c2, c3, c4, c5⟩ := lane_consts
  unfold certcheck_mach.type_lane at h
  cases t <;> (rw [← Result.ok_injective h]; first | exact c1 | exact c2 | exact c3 | exact c4 | exact c5)

/-- What a row `(la, lb, lr)` of the checker's table says of `opSig`. -/
def Row (o : Nat) (la lb lr : Nat) : Prop :=
  ∃ ins out, opSig o = some (ins, out) ∧ lr = laneCode (some out) ∧
    ((∃ x, ins = [some x] ∧ la = laneCode (some x) ∧ lb = 0) ∨
      ∃ x y, ins = [some x, some y] ∧ la = laneCode (some x) ∧ lb = laneCode (some y))

theorem row_one {k : Nat} {x t : VT} (h : opSig k = some ([some x], t)) :
    Row k (laneCode (some x)) 0 (laneCode (some t)) := ⟨_, _, h, rfl, .inl ⟨_, rfl, rfl, rfl⟩⟩

theorem row_two {k : Nat} {x y t : VT} (h : opSig k = some ([some x, some y], t)) :
    Row k (laneCode (some x)) (laneCode (some y)) (laneCode (some t)) :=
  ⟨_, _, h, rfl, .inr ⟨_, _, rfl, rfl, rfl⟩⟩

theorem row_ttt : ∀ k ∈ [1, 2, 13, 7, 14, 15, 16], Row k 1 1 1 := by
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact row_two (x := .Term) (y := .Term) (t := .Term) (by first | rfl | simp [opSig])

theorem row_iii : ∀ k ∈ [3, 4, 12, 19, 20, 21], Row k 2 2 2 := by
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact row_two (x := .I64) (y := .I64) (t := .I64) (by first | rfl | simp [opSig])

theorem row_iib : ∀ k ∈ [5, 6], Row k 2 2 4 := by
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl <;>
    exact row_two (x := .I64) (y := .I64) (t := .Bool) (by first | rfl | simp [opSig])

theorem row_ttb : ∀ k ∈ [10, 11], Row k 1 1 4 := by
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl <;>
    exact row_two (x := .Term) (y := .Term) (t := .Bool) (by first | rfl | simp [opSig])

theorem row_tt : ∀ k ∈ [8, 9], Row k 1 0 1 := by
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl <;>
    exact row_one (x := .Term) (t := .Term) (by first | rfl | simp [opSig])

theorem row_17 : Row 17 2 0 1 := row_one (x := .I64) (t := .Term) (by first | rfl | simp [opSig])
theorem row_18 : Row 18 1 0 2 := row_one (x := .Term) (t := .I64) (by first | rfl | simp [opSig])
theorem row_22 : Row 22 3 0 1 := row_one (x := .F64) (t := .Term) (by first | rfl | simp [opSig])
theorem row_23 : Row 23 1 0 3 := row_one (x := .Term) (t := .F64) (by first | rfl | simp [opSig])
theorem row_30 : Row 30 4 0 1 := row_one (x := .Bool) (t := .Term) (by first | rfl | simp [opSig])

theorem row_test {k : Nat} (g1 : 100 ≤ k) (g2 : k < 200) : Row k 1 0 4 :=
  row_one (x := .Term) (t := .Bool) (by unfold opSig; exact if_pos ⟨g1, g2⟩)

theorem row_cmp {k : Nat} (g1 : 200 ≤ k) (g2 : k < 300) : Row k 1 1 4 :=
  row_two (x := .Term) (y := .Term) (t := .Bool)
    (by unfold opSig; dsimp only; rw [if_neg (by omega), if_pos ⟨g1, g2⟩])

/-- **`op_lanes` is `opSig`** on the codes it knows. -/
theorem op_lanes_sound {o : Std.U16} {la lb lr : Std.U8}
    (h : certcheck_mach.op_lanes o = ok (some (la, lb, lr))) : Row o.val la.val lb.val lr.val := by
  obtain ⟨c0, c1, c2, c3, c4, -⟩ := lane_consts
  unfold certcheck_mach.op_lanes at h
  simp only [ssa_sym.ssa.OP_TYPE_TEST, ssa_sym.ssa.OP_CMP, ssa_sym.ssa.OP_ADD_TERM, ssa_sym.ssa.OP_SUB_TERM,
    ssa_sym.ssa.OP_MUL_TERM, ssa_sym.ssa.OP_TUPLE_GET, ssa_sym.ssa.OP_MAKE_TUPLE, ssa_sym.ssa.OP_MAKE_CONS,
    ssa_sym.ssa.OP_LIST, ssa_sym.ssa.OP_ADD_I64, ssa_sym.ssa.OP_SUB_I64, ssa_sym.ssa.OP_MUL_I64,
    ssa_sym.ssa.OP_ADD_I64_WRAP, ssa_sym.ssa.OP_SUB_I64_WRAP, ssa_sym.ssa.OP_MUL_I64_WRAP,
    ssa_sym.ssa.OP_EQ_I64, ssa_sym.ssa.OP_LT_I64, ssa_sym.ssa.OP_CONS_HEAD, ssa_sym.ssa.OP_CONS_TAIL,
    ssa_sym.ssa.OP_TEST_ARITY, ssa_sym.ssa.OP_IS_TAGGED_TUPLE, ssa_sym.ssa.OP_BOX_I64,
    ssa_sym.ssa.OP_UNBOX_I64, ssa_sym.ssa.OP_FLOAT_BOX, ssa_sym.ssa.OP_FLOAT_UNBOX,
    ssa_sym.ssa.OP_BOX_BOOL] at h
  repeat' (rw [ite_eq_iff] at h; rcases h with ⟨c, h⟩ | ⟨-, h⟩)
  all_goals first
    | (have e := Result.ok_injective h; cases e; done)
    | skip
  all_goals
    have e := Option.some.inj (Result.ok_injective h)
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, rfl, rfl⟩ := e
    simp only [c0, c1, c2, c3, c4]
  all_goals first
    | exact row_ttt _ (by rw [c]; first | decide | simp)
    | exact row_iii _ (by rw [c]; first | decide | simp)
    | exact row_iib _ (by rw [c]; first | decide | simp)
    | exact row_ttb _ (by rw [c]; first | decide | simp)
    | exact row_tt _ (by rw [c]; first | decide | simp)
    | (rw [c]; first | exact row_17 | exact row_18 | exact row_22 | exact row_23 | exact row_30)
    | exact row_test (by scalar_tac) (by scalar_tac)
    | exact row_cmp (by scalar_tac) (by scalar_tac)

/-- **`node_lane` is `laneOf`** where it names a lane. -/
theorem node_lane_sound {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {f : BeamcCore.Opt.ssa.SsaFunction}
    {x : Std.U32} {c : Std.U8} (h : certcheck_mach.node_lane ar f x = ok c) (hc : c.val ≠ 0) :
    laneCode (laneOf f (absArena ar) x.val) = c.val := by
  obtain ⟨c0, c1, c2, c3, c4, -⟩ := lane_consts
  have no {P : Prop} (e : certcheck_mach.LANE_NONE = c) : P := absurd (e ▸ c0) hc
  unfold certcheck_mach.node_lane at h
  obtain ⟨i, hi, h⟩ := (bind_eq_ok _ _ _).mp h
  have hiv : i.val = x.val := cast_usize_val hi
  dsimp only at h
  split at h
  · exact no (Result.ok_injective h)
  obtain ⟨n, hn, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨hlt, hn⟩ := vidx_ok _ _ _ hn
  have hg : (absArena ar)[x.val]? = some (absNode n) := by
    rw [absArena_get, ← hiv, List.getElem?_eq_getElem hlt, hn]; rfl
  unfold laneOf
  rw [hg]
  cases n
  case Val v _ =>
    dsimp only at h
    obtain ⟨vi, hv, h⟩ := (bind_eq_ok _ _ _).mp h
    have hvv : vi.val = v.val := cast_usize_val hv
    split at h
    · obtain ⟨t, ht, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨hl, ht⟩ := vidx_ok _ _ _ ht
      rw [type_lane_sound h]
      show laneCode (f.val_types.val[v.val]?) = _
      rw [← hvv, List.getElem?_eq_getElem hl, ht]
    · exact no (Result.ok_injective h)
  case Op o a b _ =>
    dsimp only at h
    obtain ⟨r, hr, h⟩ := (bind_eq_ok _ _ _).mp h
    cases r with
    | none => exact no (Result.ok_injective h)
    | some r =>
      obtain ⟨la, lb, lr⟩ := r
      have e : lr = c := Result.ok_injective h
      subst e
      obtain ⟨ins, out, hs, ho, -⟩ := op_lanes_sound hr
      rw [ho]
      by_cases h14 : o.val = 14
      · rw [h14] at hs; simp [absNode, h14, hs]
      · simp [absNode, h14, hs]
  case Int => rw [← Result.ok_injective h, c1]; rfl
  case AtomC => rw [← Result.ok_injective h, c1]; rfl
  case NilC => rw [← Result.ok_injective h, c1]; rfl
  case FloatC => rw [← Result.ok_injective h, c1]; rfl
  case LitC => rw [← Result.ok_injective h, c1]; rfl
  case I64C => rw [← Result.ok_injective h, c2]; rfl
  case BoolC => rw [← Result.ok_injective h, c4]; rfl
  case F64C => rw [← Result.ok_injective h, c3]; rfl
  all_goals exact no (Result.ok_injective h)

theorem none_val : ssa_sym.sym.NONE.val = BeamcProofs.SsaSym.NONE := by
  unfold ssa_sym.sym.NONE BeamcProofs.SsaSym.NONE
  first | rfl | decide | simp [core.num.U32.MAX, U32.max_eq]

theorem op_fits_sound {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {f : BeamcCore.Opt.ssa.SsaFunction}
    {o : Std.U16} {x y : Std.U32} (h : certcheck_mach.op_fits ar f o x y = ok true) :
    OpFits o.val (laneOf f (absArena ar) x.val) (laneOf f (absArena ar) y.val)
      (y.val = BeamcProofs.SsaSym.NONE) := by
  have c0 := lane_consts.1
  unfold certcheck_mach.op_fits at h
  obtain ⟨r, hr, h⟩ := (bind_eq_ok _ _ _).mp h
  cases r with
  | none => cases Result.ok_injective h
  | some r =>
    obtain ⟨la, lb, lr⟩ := r
    obtain ⟨ins, out, hs, -, row⟩ := op_lanes_sound hr
    dsimp only at h
    obtain ⟨cx, hcx, h⟩ := (bind_eq_ok _ _ _).mp h
    have ex : cx = la := by
      by_contra ne
      split at h
      · cases Result.ok_injective h
      · rename_i c; exact c (by simpa using ne)
    subst ex
    replace h : (if y = ssa_sym.sym.NONE then ok true else
        if lb = certcheck_mach.LANE_NONE then ok false else do
          let i ← certcheck_mach.node_lane ar f y
          ok (decide (i = lb))) = ok true := by
      split at h
      · cases Result.ok_injective h
      · exact h
    have fitX {t : VT} (e : cx.val = laneCode (some t)) : LaneFits (some t) (laneOf f (absArena ar) x.val) :=
      fits_of_code ((node_lane_sound hcx (by rw [e]; simp [laneCode])).trans e)
    refine ⟨ins, out, hs, ?_⟩
    by_cases hy : y = ssa_sym.sym.NONE
    · have hy' : y.val = BeamcProofs.SsaSym.NONE := by rw [hy]; exact none_val
      rcases row with ⟨t, rfl, e, -⟩ | ⟨t, u, rfl, e, -⟩
      · exact ⟨fitX e, hy'⟩
      · exact ⟨fitX e, .inl hy'⟩
    rw [if_neg hy] at h
    by_cases hl : lb = certcheck_mach.LANE_NONE
    · rw [if_pos hl] at h; cases Result.ok_injective h
    rw [if_neg hl] at h
    obtain ⟨cy, hcy, h⟩ := (bind_eq_ok _ _ _).mp h
    have ey : cy = lb := by simpa using Result.ok_injective h
    subst ey
    rcases row with ⟨t, rfl, e, z⟩ | ⟨t, u, rfl, e, e'⟩
    · exact absurd (UScalar.eq_of_val_eq (z.trans c0.symm)) hl
    · exact ⟨fitX e, .inr (fits_of_code ((node_lane_sound hcy (by rw [e']; simp [laneCode])).trans e'))⟩

/-- **One node**: a passing operation node is typed on the mirror. -/
theorem node_typed_sound {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {f : BeamcCore.Opt.ssa.SsaFunction} {n : Node}
    (h : certcheck_mach.node_typed ar f n = ok true) {o a b : Nat}
    (hn : absNode n = .op o a b ∨ absNode n = .fails o a b) :
    OpFits o (laneOf f (absArena ar) a) (laneOf f (absArena ar) b) (b = BeamcProofs.SsaSym.NONE) := by
  unfold certcheck_mach.node_typed at h
  cases n
  case Op o' a' b' =>
    dsimp only at h
    have k14 : ssa_sym.ssa.OP_MAKE_TUPLE.val = 14 := by unfold ssa_sym.ssa.OP_MAKE_TUPLE; rfl
    by_cases c : o' = ssa_sym.ssa.OP_MAKE_TUPLE
    · rw [if_pos c] at h
      have c' : o'.val = 14 := by rw [c, k14]
      have s := op_fits_sound h
      simp only [absNode, if_pos c'] at hn
      rcases hn with hn | hn
      · cases hn; rw [c'] at s; exact s
      · cases hn
    · rw [if_neg c] at h
      have c' : ¬ o'.val = 14 := fun e => c (UScalar.eq_of_val_eq (e.trans k14.symm))
      have s := op_fits_sound h
      simp only [absNode, if_neg c'] at hn
      rcases hn with hn | hn
      · cases hn; exact s
      · cases hn
  case Fails o' a' b' =>
    have s := op_fits_sound h
    rcases hn with hn | hn
    · cases hn
    · cases hn; exact s
  all_goals (rcases hn with hn | hn <;> cases hn)

/-- **SRC-TYPED**: `typed_ops_ok` passes only on an arena whose operation nodes are typed. -/
theorem typed_ops_ok_sound {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {f : BeamcCore.Opt.ssa.SsaFunction}
    (h : certcheck_mach.typed_ops_ok ar f = ok true) : TypedOps f (absArena ar) := by
  have all : ∀ (k : Nat) (n : Node), ar.nodes.val[k]? = some n → certcheck_mach.node_typed ar f n = ok true := by
    unfold certcheck_mach.typed_ops_ok certcheck_mach.typed_ops_ok_loop at h
    refine (loop_success
      (fun (y : Bool × Std.Usize) => certcheck_mach.typed_ops_ok_loop.body ar f y.1 y.2)
      (fun y => y.1 = true → ∀ (k : Nat) (n : Node), k < y.2.val →
        ar.nodes.val[k]? = some n → certcheck_mach.node_typed ar f n = ok true)
      (fun b => b = true → ∀ (k : Nat) (n : Node), ar.nodes.val[k]? = some n →
        certcheck_mach.node_typed ar f n = ok true)
      ?_ ?_ (true, 0#usize) true (fun _ k n hk _ => by simp at hk) h) rfl
    · rintro ⟨g, i⟩ ⟨g', i'⟩ hy hb ht k n hk hkn
      unfold certcheck_mach.typed_ops_ok_loop.body at hb
      dsimp only at hb hy hk ht
      split at hb
      · obtain ⟨m, hm, hb⟩ := (bind_eq_ok _ _ _).mp hb
        obtain ⟨b, hbk, hb⟩ := (bind_eq_ok _ _ _).mp hb
        obtain ⟨ok2, hok, hb⟩ := (bind_eq_ok _ _ _).mp hb
        obtain ⟨i2, hi2, hb⟩ := (bind_eq_ok _ _ _).mp hb
        have e := Result.ok_injective hb
        simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
        obtain ⟨rfl, rfl⟩ := e
        obtain ⟨hlt, hm⟩ := vidx_ok _ _ _ hm
        cases b
        · rw [if_neg (by decide)] at hok
          rw [← Result.ok_injective hok] at ht; cases ht
        rw [if_pos rfl] at hok
        have hf : g = true := (Result.ok_injective hok).trans ht
        rw [add1 hi2] at hk
        rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt' | rfl
        · exact hy hf k n hlt' hkn
        · rw [List.getElem?_eq_getElem hlt, ← hm] at hkn
          cases hkn
          exact hbk
      · cases Result.ok_injective hb
    · rintro ⟨g, i⟩ b hy hb ht k n hkn
      unfold certcheck_mach.typed_ops_ok_loop.body at hb
      dsimp only at hb hy
      split at hb
      · obtain ⟨_, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
        obtain ⟨_, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
        obtain ⟨_, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
        obtain ⟨_, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
        cases Result.ok_injective hb
      · rename_i hc
        have e := Result.ok_injective hb
        simp only [ControlFlow.done.injEq] at e
        subst e
        have hk : k < ar.nodes.val.length := (List.getElem?_eq_some_iff.mp hkn).1
        have hc' : ¬ i.val < (alloc.vec.Vec.len ar.nodes).val := hc
        simp only [alloc.vec.Vec.len_val, alloc.vec.Vec.length] at hc'
        exact hy ht k n (by omega) hkn
  rw [typedOps_iff]
  intro j o a b hj
  rw [absArena_get] at hj
  cases e : ar.nodes.val[j]? with
  | none => rw [e] at hj; rcases hj with hj | hj <;> cases hj
  | some n =>
    rw [e] at hj
    exact node_typed_sound (all j n e) (hj.imp Option.some.inj Option.some.inj)

end BeamcProofs.RouteB.Checker.TypedOpsOk
