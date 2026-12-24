import BeamcProofs.SsaSym.SrcLanes
import BeamcProofs.CertCheck.RegRoles

/-!
# `typed_ops_ok` is sound (SRC-TYPED; LV)

`check_mach` accepts only when every operation node (`Op`, `Fails`) of its final arena is of a known code, on
operands of the lanes that code asks (`certcheck_mach.typed_ops_ok`). `typedOps_of_ok` reads that as the value
layer's `TypedOps`, and `typedOps_of_checkMach` reads it off an accepted `check_mach`. The Rust lane codes are
`laneCode`; `op_lanes` is `opSig` row by row (`op_lanes_spec`).
-/

open Aeneas Aeneas.Std Result ControlFlow

set_option maxHeartbeats 2000000

namespace BeamcProofs.CertCheck.TypedOpsOk

open BeamcCore.CertCheck
open BeamcProofs.Ssa (bind_eq_ok vidx_ok add1_ok)
open BeamcProofs.Opt.Escape (loop_success)
open BeamcProofs.SsaSym (TypedOps opSig laneOf LaneFits valTypeCode)
open BeamcProofs.SsaSym.Ext (absArena absNode absArena_get laneOf_get OpFits typedOps_iff none_val)

abbrev Ty := BeamcCore.Opt.ssa.ValType

/-- The checker's code of a lane. -/
def laneCode : Ty → Nat
  | .Term => 1
  | .I64 => 2
  | .F64 => 3
  | .Bool => 4
  | .RawHeapPtr => 5

theorem laneCode_inj {s t : Ty} (h : laneCode s = laneCode t) : s = t := by
  cases s <;> cases t <;> first | rfl | exact absurd h (by decide)

theorem laneCode_ne {t : Ty} (h : 0 = laneCode t) : False := by
  cases t <;> exact absurd h (by decide)

theorem lane_none : certcheck_mach.LANE_NONE.val = 0 := by simp [certcheck_mach.LANE_NONE]
theorem lane_term : certcheck_mach.LANE_TERM.val = 1 := by simp [certcheck_mach.LANE_TERM]
theorem lane_i64 : certcheck_mach.LANE_I64.val = 2 := by simp [certcheck_mach.LANE_I64]
theorem lane_f64 : certcheck_mach.LANE_F64.val = 3 := by simp [certcheck_mach.LANE_F64]
theorem lane_bool : certcheck_mach.LANE_BOOL.val = 4 := by simp [certcheck_mach.LANE_BOOL]
theorem lane_raw : certcheck_mach.LANE_RAW.val = 5 := by simp [certcheck_mach.LANE_RAW]

/-- The lane codes `la`, `lb`, `r` are `opSig`'s row of code `o` (`lb` is `LANE_NONE` for a unary code). -/
def Row (o la lb r : Nat) : Prop :=
  ∃ x out, ((opSig o = some ([some x], out) ∧ lb = 0) ∨
    ∃ y, opSig o = some ([some x, some y], out) ∧ lb = laneCode y) ∧ la = laneCode x ∧ r = laneCode out

/-- The two sides of an `if` with a known value. -/
theorem ite_cases {α : Type} {c : Prop} [Decidable c] {a b v : α} (h : (if c then a else b) = v) :
    (c ∧ a = v) ∨ (¬ c ∧ b = v) := by
  by_cases hc : c
  · exact .inl ⟨hc, by rw [← h, if_pos hc]⟩
  · exact .inr ⟨hc, by rw [← h, if_neg hc]⟩

/-- **`op_lanes` is `opSig`.** -/
theorem op_lanes_spec {o : U16} {la lb r : U8} (h : certcheck_mach.op_lanes o = ok (some (la, lb, r))) :
    Row o.val la.val lb.val r.val := by
  unfold certcheck_mach.op_lanes at h
  simp only [ssa_sym.ssa.OP_TYPE_TEST, ssa_sym.ssa.OP_CMP, ssa_sym.ssa.OP_ADD_TERM, ssa_sym.ssa.OP_SUB_TERM,
    ssa_sym.ssa.OP_MUL_TERM, ssa_sym.ssa.OP_TUPLE_GET, ssa_sym.ssa.OP_MAKE_TUPLE, ssa_sym.ssa.OP_MAKE_CONS,
    ssa_sym.ssa.OP_LIST, ssa_sym.ssa.OP_ADD_I64, ssa_sym.ssa.OP_SUB_I64, ssa_sym.ssa.OP_MUL_I64,
    ssa_sym.ssa.OP_ADD_I64_WRAP, ssa_sym.ssa.OP_SUB_I64_WRAP, ssa_sym.ssa.OP_MUL_I64_WRAP,
    ssa_sym.ssa.OP_EQ_I64, ssa_sym.ssa.OP_LT_I64, ssa_sym.ssa.OP_CONS_HEAD, ssa_sym.ssa.OP_CONS_TAIL,
    ssa_sym.ssa.OP_TEST_ARITY, ssa_sym.ssa.OP_IS_TAGGED_TUPLE, ssa_sym.ssa.OP_BOX_I64, ssa_sym.ssa.OP_UNBOX_I64,
    ssa_sym.ssa.OP_FLOAT_BOX, ssa_sym.ssa.OP_FLOAT_UNBOX, ssa_sym.ssa.OP_BOX_BOOL] at h
  repeat' (replace h := ite_cases h; rcases h with ⟨_, h⟩ | ⟨_, h⟩)
  all_goals
    have e := Result.ok_injective h
    first
      | (simp only [reduceCtorEq] at e; done)
      | (simp only [Option.some.injEq, Prod.mk.injEq] at e
         obtain ⟨rfl, rfl, rfl⟩ := e
         clear h
         first
           | refine ⟨.Term, .Bool, .inl ⟨?_, lane_none⟩, lane_term, lane_bool⟩
           | refine ⟨.Term, .Term, .inl ⟨?_, lane_none⟩, lane_term, lane_term⟩
           | refine ⟨.Term, .I64, .inl ⟨?_, lane_none⟩, lane_term, lane_i64⟩
           | refine ⟨.Term, .F64, .inl ⟨?_, lane_none⟩, lane_term, lane_f64⟩
           | refine ⟨.I64, .Term, .inl ⟨?_, lane_none⟩, lane_i64, lane_term⟩
           | refine ⟨.F64, .Term, .inl ⟨?_, lane_none⟩, lane_f64, lane_term⟩
           | refine ⟨.Bool, .Term, .inl ⟨?_, lane_none⟩, lane_bool, lane_term⟩
           | refine ⟨.Term, .Bool, .inr ⟨.Term, ?_, lane_term⟩, lane_term, lane_bool⟩
           | refine ⟨.Term, .Term, .inr ⟨.Term, ?_, lane_term⟩, lane_term, lane_term⟩
           | refine ⟨.I64, .I64, .inr ⟨.I64, ?_, lane_i64⟩, lane_i64, lane_i64⟩
           | refine ⟨.I64, .Bool, .inr ⟨.I64, ?_, lane_i64⟩, lane_i64, lane_bool⟩
         first
           | (subst_vars; rfl)
           | (subst_vars; simp [opSig]; done)
           | (unfold opSig; rw [if_pos (by constructor <;> scalar_tac)])
           | (unfold opSig; rw [if_neg (by rintro ⟨-, -⟩; scalar_tac), if_pos (by constructor <;> scalar_tac)]))

/-- A lane the checker reads off a type. -/
theorem type_lane_spec {t : Ty} {l : U8} (h : certcheck_mach.type_lane t = ok l) : l.val = laneCode t := by
  unfold certcheck_mach.type_lane at h
  cases t <;> (have e := Result.ok_injective h; subst e)
  · exact lane_term
  · exact lane_i64
  · exact lane_f64
  · exact lane_bool
  · exact lane_raw

/-- **`node_lane` is `laneOf`** at a node with a lane. -/
theorem node_lane_spec {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {f : BeamcCore.Opt.ssa.SsaFunction} {x : U32} {l : U8}
    {t : Ty} (h : certcheck_mach.node_lane ar f x = ok l) (hl : l.val = laneCode t) :
    laneOf f (absArena ar) x.val = some t := by
  have none_ {l : U8} (h : ok certcheck_mach.LANE_NONE = ok l) (hl : l.val = laneCode t) : False := by
    rw [← Result.ok_injective h, lane_none] at hl
    exact laneCode_ne hl
  have at_ {c : U8} {s : Ty} (h : ok c = ok l) (hc : c.val = laneCode s) : s = t := by
    rw [← Result.ok_injective h, hc] at hl
    exact laneCode_inj hl
  unfold certcheck_mach.node_lane at h
  obtain ⟨i, hi, h⟩ := (bind_eq_ok _ _ _).mp h
  have ei : i.val = x.val := by rw [← Result.ok_injective hi]; scalar_tac
  try dsimp only at h
  split at h
  · exact (none_ h hl).elim
  obtain ⟨n, hn, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨hlt, en⟩ := vidx_ok _ _ _ hn
  have hg : ar.nodes.val[x.val]? = some n := by rw [← ei, List.getElem?_eq_getElem hlt, ← en]
  rw [laneOf_get (n := absNode n) (by rw [absArena_get, hg]; rfl)]
  cases n with
  | Val v =>
    try dsimp only at h
    obtain ⟨j, hj, h⟩ := (bind_eq_ok _ _ _).mp h
    have ej : j.val = v.val := by rw [← Result.ok_injective hj]; scalar_tac
    try dsimp only at h
    split at h
    · obtain ⟨vt, hvt, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨hlv, ev⟩ := vidx_ok _ _ _ hvt
      show f.val_types.val[v.val]? = some t
      have e : vt = t := laneCode_inj ((type_lane_spec h).symm.trans hl)
      rw [← ej, List.getElem?_eq_getElem hlv, ← ev, e]
    · exact (none_ h hl).elim
  | Int _ => obtain rfl := at_ (s := .Term) h lane_term; rfl
  | AtomC _ => obtain rfl := at_ (s := .Term) h lane_term; rfl
  | NilC => obtain rfl := at_ (s := .Term) h lane_term; rfl
  | FloatC _ => obtain rfl := at_ (s := .Term) h lane_term; rfl
  | LitC _ => obtain rfl := at_ (s := .Term) h lane_term; rfl
  | I64C _ => obtain rfl := at_ (s := .I64) h lane_i64; rfl
  | BoolC _ => obtain rfl := at_ (s := .Bool) h lane_bool; rfl
  | F64C _ => obtain rfl := at_ (s := .F64) h lane_f64; rfl
  | Op o a b =>
    have e : laneOf f [absNode (.Op o a b)] 0 = (opSig o.val).map (·.2) := by
      show laneOf f [if o.val = 14 then .op 14 b.val a.val else .op o.val a.val b.val] 0 = _
      split
      · rename_i h14
        rw [h14]
        rfl
      · rfl
    rw [e]
    try dsimp only at h
    obtain ⟨o1, ho, h⟩ := (bind_eq_ok _ _ _).mp h
    rcases o1 with _ | ⟨la, lb, r⟩
    · exact (none_ h hl).elim
    · have er : r = l := Result.ok_injective h
      obtain ⟨_, out, hs, -, hr⟩ := op_lanes_spec ho
      have eo : out = t := laneCode_inj (by rw [← hr, er, hl])
      rcases hs with ⟨hs, -⟩ | ⟨_, hs, -⟩ <;> rw [hs, eo] <;> rfl
  | _ => exact (none_ h hl).elim

theorem laneFits_self (t : Ty) : LaneFits (some t) (some t) := by
  show (some t).map valTypeCode = some (valTypeCode t)
  rfl

/-- **`op_fits` is `OpFits`.** -/
theorem op_fits_spec {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {f : BeamcCore.Opt.ssa.SsaFunction} {o : U16} {x y : U32}
    (h : certcheck_mach.op_fits ar f o x y = ok true) :
    OpFits o.val (laneOf f (absArena ar) x.val) (laneOf f (absArena ar) y.val) (y.val = BeamcProofs.SsaSym.NONE) := by
  unfold certcheck_mach.op_fits at h
  obtain ⟨o1, ho, h⟩ := (bind_eq_ok _ _ _).mp h
  rcases o1 with _ | ⟨la, lb, r⟩
  · exact absurd (show false = true from Result.ok_injective h) (by decide)
  try dsimp only at h
  obtain ⟨i, hi, h⟩ := (bind_eq_ok _ _ _).mp h
  split at h
  · exact absurd (Result.ok_injective h) (by decide)
  rename_i hne
  have ei : i.val = la.val := by simpa using hne
  obtain ⟨tx, out, hs, hx, -⟩ := op_lanes_spec ho
  have lx := node_lane_spec hi (ei.trans hx)
  split at h
  · rename_i hy
    have yn : y.val = BeamcProofs.SsaSym.NONE := by rw [hy, none_val]
    rcases hs with ⟨hs, -⟩ | ⟨ty, hs, -⟩
    · exact ⟨_, _, hs, by rw [lx]; exact laneFits_self tx, yn⟩
    · exact ⟨_, _, hs, by rw [lx]; exact laneFits_self tx, .inl yn⟩
  split at h
  · exact absurd (Result.ok_injective h) (by decide)
  rename_i hlb
  obtain ⟨i1, hi1, h⟩ := (bind_eq_ok _ _ _).mp h
  have e1 : i1 = lb := of_decide_eq_true (Result.ok_injective h)
  rcases hs with ⟨-, h0⟩ | ⟨ty, hs, hy⟩
  · exact absurd (UScalar.eq_of_val_eq (by rw [h0, lane_none])) hlb
  · have ly := node_lane_spec hi1 (by rw [e1]; exact hy)
    exact ⟨_, _, hs, by rw [lx]; exact laneFits_self tx, .inr (by rw [ly]; exact laneFits_self ty)⟩

/-- **`typed_ops_ok`'s loop**: accepted, every node passed `node_typed`. -/
theorem nodes_typed {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {f : BeamcCore.Opt.ssa.SsaFunction}
    (h : certcheck_mach.typed_ops_ok ar f = ok true) :
    ∀ (k : Nat) (n : BeamcCore.Opt.ssa_sym.sym.Node), ar.nodes.val[k]? = some n →
      certcheck_mach.node_typed ar f n = ok true := by
  unfold certcheck_mach.typed_ops_ok certcheck_mach.typed_ops_ok_loop at h
  refine (loop_success _
    (fun y : Bool × Usize => y.1 = true → ∀ (k : Nat) (n : BeamcCore.Opt.ssa_sym.sym.Node), k < y.2.val →
      ar.nodes.val[k]? = some n → certcheck_mach.node_typed ar f n = ok true)
    (fun b => b = true → ∀ (k : Nat) (n : BeamcCore.Opt.ssa_sym.sym.Node), ar.nodes.val[k]? = some n →
      certcheck_mach.node_typed ar f n = ok true) ?_ ?_ _ _ (fun _ k n hk => absurd hk (by simp)) h) rfl
  · rintro ⟨ok1, i⟩ ⟨ok2, i'⟩ inv step
    unfold certcheck_mach.typed_ops_ok_loop.body at step
    dsimp only at step inv ⊢
    split at step
    · obtain ⟨n, hn, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨b, hb, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨ok3, h3, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨i2, hi2, step⟩ := (bind_eq_ok _ _ _).mp step
      have e := Result.ok_injective step
      simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
      obtain ⟨e1, e2⟩ := e
      obtain ⟨hlt, en⟩ := vidx_ok _ _ _ hn
      have hi1 := add1_ok _ _ hi2
      intro hok k m hk hkm
      rw [← e1] at hok
      rw [← e2, hi1] at hk
      subst hok
      cases b with
      | false => exact absurd (show false = true from Result.ok_injective h3) (by decide)
      | true =>
        have hok1 : ok1 = true := Result.ok_injective h3
        rcases Nat.lt_or_ge k i.val with lt | ge
        · exact inv hok1 k m lt hkm
        · obtain rfl : k = i.val := by omega
          rw [List.getElem?_eq_getElem hlt, ← en] at hkm
          rw [← Option.some.inj hkm]
          exact hb
    · cases Result.ok_injective step
  · rintro ⟨ok1, i⟩ r inv step
    unfold certcheck_mach.typed_ops_ok_loop.body at step
    dsimp only at step inv
    split at step
    · obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
      cases Result.ok_injective step
    · rename_i hge
      have e := Result.ok_injective step
      simp only [ControlFlow.done.injEq] at e
      intro hr k n hkn
      have hge : ¬ i.val < (alloc.vec.Vec.len ar.nodes).val := hge
      simp only [alloc.vec.Vec.len_val, alloc.vec.Vec.length] at hge
      obtain ⟨hk, -⟩ := List.getElem?_eq_some_iff.mp hkn
      exact inv (e.trans hr) k n (by omega) hkn

/-- **`typed_ops_ok` gives `TypedOps`** (SRC-TYPED). -/
theorem typedOps_of_ok {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {f : BeamcCore.Opt.ssa.SsaFunction}
    (h : certcheck_mach.typed_ops_ok ar f = ok true) : TypedOps f (absArena ar) := by
  rw [typedOps_iff]
  intro j o a b hj
  rw [absArena_get] at hj
  rcases hn : ar.nodes.val[j]? with _ | n
  · rw [hn] at hj
    rcases hj with hj | hj <;> cases hj
  rw [hn] at hj
  have t := nodes_typed h j n hn
  rcases hj with hj | hj
  · have hj : absNode n = .op o a b := Option.some.inj hj
    cases n with
    | Op o' x y =>
      have hj : (if o'.val = 14 then BeamcProofs.SsaSym.Node.op 14 y.val x.val else .op o'.val x.val y.val) =
        .op o a b := hj
      unfold certcheck_mach.node_typed at t
      try dsimp only at t
      split at t
      · rename_i h14
        have v14 : o'.val = 14 := by rw [h14]; simp [ssa_sym.ssa.OP_MAKE_TUPLE]
        rw [if_pos v14] at hj
        have s := op_fits_spec t
        rw [v14] at s
        obtain ⟨rfl, rfl, rfl⟩ := BeamcProofs.SsaSym.Node.op.inj hj
        exact s
      · rename_i h14
        have v14 : ¬ o'.val = 14 := fun e =>
          h14 (UScalar.eq_of_val_eq (by rw [e]; simp [ssa_sym.ssa.OP_MAKE_TUPLE]))
        rw [if_neg v14] at hj
        obtain ⟨rfl, rfl, rfl⟩ := BeamcProofs.SsaSym.Node.op.inj hj
        exact op_fits_spec t
    | _ => exact absurd hj (by simp [absNode])
  · have hj : absNode n = .fails o a b := Option.some.inj hj
    cases n with
    | Fails o' x y =>
      have hj : BeamcProofs.SsaSym.Node.fails o'.val x.val y.val = .fails o a b := hj
      obtain ⟨rfl, rfl, rfl⟩ := BeamcProofs.SsaSym.Node.fails.inj hj
      exact op_fits_spec t
    | Op o' x y =>
      have hj : (if o'.val = 14 then BeamcProofs.SsaSym.Node.op 14 y.val x.val else .op o'.val x.val y.val) =
        .fails o a b := hj
      split at hj <;> cases hj
    | _ => exact absurd hj (by simp [absNode])

/-- **SRC-TYPED**: the arena an accepted `check_mach` ends in has typed operation nodes. -/
theorem typedOps_of_checkMach {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena} {f : BeamcCore.Opt.ssa.SsaFunction}
    {vals : Slice BeamcCore.Opt.witness.ValFact} {segs : Slice opt_verify.seg.Segment}
    {cert : BeamcCore.Opt.certfmt.Cert} {abi : certcheck_mach.path_check.Abi}
    (h : certcheck_mach.path_check.check_mach ar f vals segs cert abi = ok (opt_verify.VALID, ar')) :
    TypedOps f (absArena ar') := by
  obtain ⟨-, -, -, -, -, ht⟩ := BeamcProofs.CertCheck.RegRoles.checkMach_roles h
  exact typedOps_of_ok ht

end BeamcProofs.CertCheck.TypedOpsOk
