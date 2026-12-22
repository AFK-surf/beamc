import BeamcProofs.Top.NarrowRegisters
import BeamcProofs.Sim.BeamToSsa.LiftLiteralValue
import BeamcProofs.Opt.Extracted.CoreToFullSsaPool

/-! # The narrow build's literals, select keys and tagged-tuple arities (E1, `check_narrow` batch 2)

`check_narrow` refuses, fail closed, a module outside `module_literals_keys_narrow`: a literal whose
ETF decoding has a native record node, a `select_val` / `select_tuple_arity` key that is not a small
integer or an atom (the lifter's `switch_key` reads every key as a `Switch` case, never the
compare-chain fallback), or an `is_tagged_tuple` whose arity is not an unsigned within `u32`.

* `recordFreeLiterals_of_narrow : RecordFreeLiterals real.beam`
* `switchKeysOk_of_narrow : SwitchKeysOk real.beam` (`SELECT-SWITCH-KEYS`)
* `taggedArityU32_of_narrow : TaggedArityU32 real.beam` (`TAGGED-ARITY-U32`)
-/

namespace BeamcProofs.Top.NarrowLiterals

open Aeneas Aeneas.Std Result ControlFlow
open beamc_core BeamcCore.Opt
open BeamcProofs.Ssa (add1_ok bind_eq_ok loop_ind)
open BeamcProofs.Lift.AtomTable (vec_index_ok)

private theorem vec_lt {α} (k : Usize) (v : alloc.vec.Vec α) :
    (k < alloc.vec.Vec.len v) ↔ k.val < v.val.length := by
  change k.val < (alloc.vec.Vec.len v).val ↔ _
  simp [alloc.vec.Vec.len]

/-- What the narrow build's literal scan gives of one decoded chunk: no native record node, and
`LiteralShapes` (`record_free` and `literal_shapes`). -/
def LitOk (term : beamc_core.beam.etf.EtfTerm) : Prop :=
  (∀ node ∈ term.nodes.val, ∀ flags md n ks vs, node ≠ .NativeRecord flags md n ks vs) ∧
    BeamcProofs.Sim.BeamToSsa.LiftLiteralValue.LiteralShapes term

/-- After ETF-decoding every literal chunk, no node is a native record. -/
def RecordFreeLiterals (beam : BeamcCore.Lift.beam.BeamProgram) : Prop :=
  ∀ m ∈ beam.modules.val, ∀ bytes ∈ m.literals.val, ∀ term,
    beamc_core.beam.etf.decode_etf (alloc.vec.Vec.deref bytes) = ok (.Ok term) →
    ∀ node ∈ term.nodes.val, ∀ flags md n ks vs, node ≠ .NativeRecord flags md n ks vs

/-- A key the lifter's `switch_key` reads as a `Switch` case. -/
def SwitchKeyShape : beamc_core.beam.BeamArg → Prop
  | .LiteralInt x => BeamcCore.Lift.ssa.program.small_fits x = ok true
  | .Unsigned x => x.val < 2 ^ 59
  | .Atom _ => True
  | _ => False

/-- **`SELECT-SWITCH-KEYS`**: every key of every `select_val` / `select_tuple_arity` list is a small
integer or an atom. -/
def SwitchKeysOk (beam : BeamcCore.Lift.beam.BeamProgram) : Prop :=
  ∀ m ∈ beam.modules.val, ∀ ins ∈ m.code.val,
    (ins.opcode = beamc_core.beam.opcodes.OP_SELECT_VAL ∨
      ins.opcode = beamc_core.beam.opcodes.OP_SELECT_TUPLE_ARITY) →
    ∀ items, ins.args.val[2]? = some (.List items) →
      ∀ k (hk : k + 1 < items.val.length), k % 2 = 0 → SwitchKeyShape (items.val[k]'(by omega))

/-- **`TAGGED-ARITY-U32`**: every `is_tagged_tuple` names its arity as an unsigned within `u32`. -/
def TaggedArityU32 (beam : BeamcCore.Lift.beam.BeamProgram) : Prop :=
  ∀ m ∈ beam.modules.val, ∀ ins ∈ m.code.val, ins.opcode = beamc_core.beam.opcodes.OP_IS_TAGGED_TUPLE →
    ∃ x : U64, ins.args.val[2]? = some (.Unsigned x) ∧ x.val < 2 ^ 32

/-! ### The checks answering `true` -/

theorem switch_key_shape_true {a : beamc_core.beam.BeamArg}
    (h : BeamcCore.Lift.ssa.program.switch_key_shape a = ok true) : SwitchKeyShape a := by
  cases a <;> simp only [BeamcCore.Lift.ssa.program.switch_key_shape, ok.injEq] at h <;>
    simp only [SwitchKeyShape]
  case LiteralInt x => exact h
  case Unsigned x =>
    obtain ⟨i, hi, h⟩ := (bind_eq_ok _ _ _).mp h
    have e : (1#u64 <<< 59#i32 : Result U64) = ok 576460752303423488#u64 := by rfl
    rw [e] at hi
    cases Result.ok_injective hi
    have := Result.ok_injective h
    simp only [decide_eq_true_eq] at this
    have lt : x.val < (576460752303423488#u64 : U64).val := this
    have v : (576460752303423488#u64 : U64).val = 2 ^ 59 := by rfl
    omega
  all_goals first | trivial | cases h

/-- The key loop of `select_keys_narrow` answering `true`. -/
theorem keys_loop_true {items : alloc.vec.Vec beamc_core.beam.BeamArg}
    {loopFn : alloc.vec.Vec beamc_core.beam.BeamArg → Bool → Usize → Result Bool}
    (shape : ∀ ok0 k0, loopFn items ok0 k0 =
      loop (fun (z : Bool × Usize) => do
        let i ← z.2 + 1#usize
        if i < alloc.vec.Vec.len items then do
          let ba ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice beamc_core.beam.BeamArg) items z.2
          let b ← BeamcCore.Lift.ssa.program.switch_key_shape ba
          let k1 ← z.2 + 2#usize
          ok (cont (z.1 && b, k1))
        else ok (done z.1)) (ok0, k0))
    (h : loopFn items true 0#usize = ok true) :
    ∀ k (hk : k + 1 < items.val.length), k % 2 = 0 → SwitchKeyShape (items.val[k]'(by omega)) := by
  rw [shape] at h
  refine loop_ind _ (fun (z : Bool × Usize) => items.val.length + 2 - z.2.val)
    (fun z => z.2.val % 2 = 0 ∧ (z.1 = true → ∀ k (hz : k < z.2.val) (hk : k + 1 < items.val.length),
      k % 2 = 0 → SwitchKeyShape (items.val[k]'(by omega))))
    (fun y => y = true → ∀ k (hk : k + 1 < items.val.length), k % 2 = 0 →
      SwitchKeyShape (items.val[k]'(by omega))) ?_ (true, 0#usize) true
    ⟨by simp, fun _ k hz => absurd hz (by simp)⟩ h rfl
  rintro ⟨ok1, k⟩ ⟨keven, hinv⟩
  dsimp only at keven hinv
  dsimp only
  constructor
  · intro y hy hyt
    obtain ⟨i, hi, hy⟩ := (bind_eq_ok _ _ _).mp hy
    have iv := add1_ok _ _ hi
    split at hy
    · obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
      obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
      obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
      cases Result.ok_injective hy
    · rename_i hge
      rw [vec_lt] at hge
      have hy' := Result.ok_injective hy
      simp only [done.injEq] at hy'
      subst hy'
      intro k' hk' ke
      exact hinv hyt k' (by omega) hk' ke
  · intro x' hx
    obtain ⟨i, hi, hx⟩ := (bind_eq_ok _ _ _).mp hx
    have iv := add1_ok _ _ hi
    split at hx
    · rename_i hlt
      rw [vec_lt] at hlt
      obtain ⟨ba, hba, hx⟩ := (bind_eq_ok _ _ _).mp hx
      obtain ⟨b, hb, hx⟩ := (bind_eq_ok _ _ _).mp hx
      obtain ⟨k1, hk1, hx⟩ := (bind_eq_ok _ _ _).mp hx
      have hk1v : k1.val = k.val + 2 := by
        have := UScalar.add_equiv k 2#usize
        rw [hk1] at this; simp at this; simpa using this.2.1
      have hx' := Result.ok_injective hx
      simp only [cont.injEq] at hx'
      subst hx'
      refine ⟨⟨by dsimp only; omega, fun hok k' hz hk' ke => ?_⟩, by dsimp only; omega⟩
      dsimp only at hok hz
      simp only [Bool.and_eq_true] at hok
      obtain ⟨_, hbav⟩ := vec_index_ok hba
      by_cases lt : k' < k.val
      · exact hinv hok.1 k' lt hk' ke
      · have e : k' = k.val := by omega
        subst e
        rw [hok.2] at hb
        rw [← hbav]
        exact switch_key_shape_true hb
    · cases Result.ok_injective hx

/-- `select_keys_narrow` answering `true`. -/
theorem select_keys_narrow_true {ins : beamc_core.beam.BeamInstr}
    (h : BeamcCore.Lift.ssa.program.select_keys_narrow ins = ok true) :
    (ins.opcode = beamc_core.beam.opcodes.OP_SELECT_VAL ∨
      ins.opcode = beamc_core.beam.opcodes.OP_SELECT_TUPLE_ARITY) →
    ∀ items, ins.args.val[2]? = some (.List items) →
      ∀ k (hk : k + 1 < items.val.length), k % 2 = 0 → SwitchKeyShape (items.val[k]'(by omega)) := by
  intro _ items at2
  have len : 2 < ins.args.val.length := (List.getElem?_eq_some_iff.mp at2).1
  have idx := BeamcProofs.Sim.BeamToSsa.LiftRegisters.indexed_of_getElem? ins.args 2#usize _ at2
  have gt : alloc.vec.Vec.len ins.args > 2#usize := by
    change (2#usize : Usize).val < (alloc.vec.Vec.len ins.args).val
    simp [alloc.vec.Vec.len]; omega
  unfold BeamcCore.Lift.ssa.program.select_keys_narrow at h
  split at h
  · rw [if_pos gt, idx, bind_ok] at h
    exact keys_loop_true (loopFn := BeamcCore.Lift.ssa.program.select_keys_narrow_loop0)
      (fun _ _ => by unfold BeamcCore.Lift.ssa.program.select_keys_narrow_loop0; rfl) h
  · split at h
    · rw [if_pos gt, idx, bind_ok] at h
      exact keys_loop_true (loopFn := BeamcCore.Lift.ssa.program.select_keys_narrow_loop1)
        (fun _ _ => by unfold BeamcCore.Lift.ssa.program.select_keys_narrow_loop1; rfl) h
    · rename_i h1 h2
      exact absurd ‹_› (by tauto)

/-- `tagged_arity_narrow` answering `true`. -/
theorem tagged_arity_narrow_true {ins : beamc_core.beam.BeamInstr}
    (h : BeamcCore.Lift.ssa.program.tagged_arity_narrow ins = ok true) :
    ins.opcode = beamc_core.beam.opcodes.OP_IS_TAGGED_TUPLE →
      ∃ x : U64, ins.args.val[2]? = some (.Unsigned x) ∧ x.val < 2 ^ 32 := by
  intro op
  unfold BeamcCore.Lift.ssa.program.tagged_arity_narrow at h
  rw [if_pos op] at h
  try dsimp only at h
  split at h
  · rename_i gt
    have len : 2 < ins.args.val.length := by
      have : (2#usize : Usize).val < (alloc.vec.Vec.len ins.args).val := gt
      simpa [alloc.vec.Vec.len] using this
    have idx := BeamcProofs.Sim.BeamToSsa.LiftRegisters.indexed_of_getElem? ins.args 2#usize
      (ins.args.val[2]'len) (List.getElem?_eq_getElem _)
    rw [idx, bind_ok] at h
    generalize ha : ins.args.val[2]'len = a at h
    cases a <;> simp only [ok.injEq, Bool.false_eq_true] at h
    case Unsigned x =>
      obtain ⟨i1, hi1, h⟩ := (bind_eq_ok _ _ _).mp h
      simp only [lift] at hi1
      cases Result.ok_injective hi1
      have := Result.ok_injective h
      simp only [decide_eq_true_eq] at this
      have le : x.val ≤ (UScalar.cast .U64 core.num.U32.MAX).val := this
      rw [UScalar.cast_val_eq] at le
      refine ⟨x, by rw [List.getElem?_eq_getElem len, ha], ?_⟩
      have m : core.num.U32.MAX.val = 4294967295 := by
        simp [core.num.U32.MAX, U32.max, U32.rMax, U32.numBits]
      simp only [UScalarTy.U64_numBits_eq, m] at le
      omega
  · cases Result.ok_injective h

/-- `record_free` answering `true`. -/
theorem record_free_true {t : beamc_core.beam.etf.EtfTerm}
    (h : BeamcCore.Lift.ssa.program.record_free t = ok true) :
    ∀ node ∈ t.nodes.val, ∀ flags md n ks vs, node ≠ .NativeRecord flags md n ks vs := by
  unfold BeamcCore.Lift.ssa.program.record_free BeamcCore.Lift.ssa.program.record_free_loop at h
  refine loop_ind _ (fun (z : Bool × Usize) => t.nodes.val.length - z.2.val)
    (fun z => z.1 = true → ∀ j (hz : j < z.2.val) (hl : j < t.nodes.val.length), ∀ flags md n ks vs,
      t.nodes.val[j]'hl ≠ .NativeRecord flags md n ks vs)
    (fun y => y = true → ∀ node ∈ t.nodes.val, ∀ flags md n ks vs, node ≠ .NativeRecord flags md n ks vs)
    ?_ (true, 0#usize) true (fun _ j hz => absurd hz (by simp)) h rfl
  rintro ⟨ok1, k⟩ hinv
  dsimp only at hinv
  dsimp only
  simp only [BeamcCore.Lift.ssa.program.record_free_loop.body]
  constructor
  · intro y hy hyt
    split at hy
    · obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
      obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
      obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
      cases Result.ok_injective hy
    · rename_i hge
      rw [vec_lt] at hge
      have hy' := Result.ok_injective hy
      simp only [done.injEq] at hy'
      subst hy'
      intro node hn
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hn
      exact hinv hyt j (by omega) hj
  · intro x' hx
    split at hx
    · rename_i hlt
      rw [vec_lt] at hlt
      obtain ⟨en, hen, hx⟩ := (bind_eq_ok _ _ _).mp hx
      obtain ⟨b, hb, hx⟩ := (bind_eq_ok _ _ _).mp hx
      obtain ⟨k1, hk1, hx⟩ := (bind_eq_ok _ _ _).mp hx
      have hk1v := add1_ok _ _ hk1
      have hx' := Result.ok_injective hx
      simp only [cont.injEq] at hx'
      subst hx'
      refine ⟨fun hok j hz hl => ?_, by dsimp only; omega⟩
      dsimp only at hok hz
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
      obtain ⟨_, henv⟩ := vec_index_ok hen
      rcases Nat.lt_succ_iff_lt_or_eq.mp (hk1v ▸ hz) with hz | rfl
      · exact hinv hok.1 j hz hl
      · intro flags md n ks vs e
        rw [← henv] at e
        subst e
        cases b
        · simp at hb
        · simp at hok
    · cases Result.ok_injective hx

private theorem usize_max_le : Usize.max ≤ 18446744073709551615 := by
  rcases Usize.bounds_eq with h | h <;> rw [h] <;> simp [U32.max, U64.max, U32.numBits, U64.numBits]

private theorem cast_len_val {α} (v : alloc.vec.Vec α) :
    (UScalar.cast .U64 (alloc.vec.Vec.len v)).val = v.val.length := by
  rw [UScalar.cast_val_eq]
  have hl := v.property
  have hm := usize_max_le
  have e : (alloc.vec.Vec.len v).val = v.val.length := by simp [alloc.vec.Vec.len]
  rw [e]
  apply Nat.mod_eq_of_lt
  simp only [UScalarTy.U64_numBits_eq, Nat.reducePow]
  omega

/-- `literal_shapes` answering `true`. -/
theorem literal_shapes_true {t : beamc_core.beam.etf.EtfTerm}
    (h : BeamcCore.Lift.ssa.program.literal_shapes t = ok true) :
    BeamcProofs.Sim.BeamToSsa.LiftLiteralValue.LiteralShapes t := by
  unfold BeamcCore.Lift.ssa.program.literal_shapes BeamcCore.Lift.ssa.program.literal_shapes_loop at h
  have done := loop_ind _ (fun (z : Bool × Usize) => t.nodes.val.length - z.2.val)
    (fun z => z.1 = true → ∀ j (hz : j < z.2.val) (node : beamc_core.beam.etf.EtfNode),
      t.nodes.val[j]? = some node →
      (∀ keys values, node = .Map keys values → keys.val.length = values.val.length) ∧
      (∀ bytes size, node = .Binary bytes size → size.val ≤ bytes.val.length * 8) ∧
      (∀ m f a, node = .Export m f a → m.val < j ∧ f.val < j))
    (fun y => y = true → BeamcProofs.Sim.BeamToSsa.LiftLiteralValue.LiteralShapes t) ?_
    (true, 0#usize) true (fun _ j hz => absurd hz (by simp)) h rfl
  · exact done
  rintro ⟨ok1, k⟩ hinv
  dsimp only at hinv
  dsimp only
  simp only [BeamcCore.Lift.ssa.program.literal_shapes_loop.body]
  constructor
  · intro y hy hyt
    split at hy
    · obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
      obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
      obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
      cases Result.ok_injective hy
    · rename_i hge
      rw [vec_lt] at hge
      have hy' := Result.ok_injective hy
      simp only [done.injEq] at hy'
      subst hy'
      intro j node at_
      exact hinv hyt j (by have := (List.getElem?_eq_some_iff.mp at_).1; omega) node at_
  · intro x' hx
    split at hx
    · rename_i hlt
      rw [vec_lt] at hlt
      obtain ⟨en, hen, hx⟩ := (bind_eq_ok _ _ _).mp hx
      obtain ⟨b, hb, hx⟩ := (bind_eq_ok _ _ _).mp hx
      obtain ⟨k1, hk1, hx⟩ := (bind_eq_ok _ _ _).mp hx
      have hk1v := add1_ok _ _ hk1
      have hx' := Result.ok_injective hx
      simp only [cont.injEq] at hx'
      subst hx'
      refine ⟨fun hok j hz node at_ => ?_, by dsimp only; omega⟩
      dsimp only at hok hz
      simp only [Bool.and_eq_true] at hok
      obtain ⟨_, henv⟩ := vec_index_ok hen
      rcases Nat.lt_succ_iff_lt_or_eq.mp (hk1v ▸ hz) with hz | rfl
      · exact hinv hok.1 j hz node at_
      · rw [List.getElem?_eq_getElem hlt, ← henv, Option.some.injEq] at at_
        subst at_
        rw [hok.2] at hb
        refine ⟨fun keys values e => ?_, fun bytes size e => ?_, fun m f a e => ?_⟩
        · subst e
          simp only [alloc.vec.Vec.len] at hb
          have := of_decide_eq_true (Result.ok_injective hb)
          have := congrArg UScalar.val this
          simpa using this
        · subst e
          obtain ⟨i3, hi3, hb⟩ := (bind_eq_ok _ _ _).mp hb
          obtain ⟨i4, hi4, hb⟩ := (bind_eq_ok _ _ _).mp hb
          have le := of_decide_eq_true (Result.ok_injective hb)
          have c3 : i3.val = bytes.val.length := by
            simp only [lift, ok.injEq] at hi3
            rw [← hi3]
            exact cast_len_val bytes
          have c4 : i4.val = i3.val * 8 := by
            have e := UScalar.mul_equiv i3 8#u64
            have h' : UScalar.mul i3 8#u64 = ok i4 := hi4
            rw [h'] at e; simp at e; exact e.2.1
          change size.val ≤ i4.val at le
          omega
        · subst e
          obtain ⟨i2, hi2, hb⟩ := (bind_eq_ok _ _ _).mp hb
          obtain ⟨i3, hi3, hb⟩ := (bind_eq_ok _ _ _).mp hb
          simp only [lift, ok.injEq] at hi2 hi3
          subst hi2 hi3
          have both := Result.ok_injective hb
          simp only [Bool.and_eq_true, decide_eq_true_eq] at both
          obtain ⟨b1, b2⟩ := both
          have cm : (UScalar.cast .Usize m).val = m.val := U32.cast_Usize_val_eq m
          have cf : (UScalar.cast .Usize f).val = f.val := U32.cast_Usize_val_eq f
          have l1 : (UScalar.cast .Usize m).val < k.val := b1
          have l2 : (UScalar.cast .Usize f).val < k.val := b2
          exact ⟨by omega, by omega⟩
    · cases Result.ok_injective hx

/-- What `module_literals_keys_narrow` guarantees of one module. -/
def ModuleNarrow (m : beamc_core.beam.BeamModule) : Prop :=
  (∀ bytes ∈ m.literals.val, ∀ term,
    beamc_core.beam.etf.decode_etf (alloc.vec.Vec.deref bytes) = ok (.Ok term) →
    LitOk term) ∧
  ∀ ins ∈ m.code.val, BeamcCore.Lift.ssa.program.select_keys_narrow ins = ok true ∧
    BeamcCore.Lift.ssa.program.tagged_arity_narrow ins = ok true

theorem module_literals_keys_narrow_true {m : beamc_core.beam.BeamModule}
    (h : BeamcCore.Lift.ssa.program.module_literals_keys_narrow m = ok true) : ModuleNarrow m := by
  unfold BeamcCore.Lift.ssa.program.module_literals_keys_narrow at h
  obtain ⟨⟨v, ok1⟩, h1, h⟩ := (bind_eq_ok _ _ _).mp h
  try dsimp only at h
  -- the literal loop
  unfold BeamcCore.Lift.ssa.program.module_literals_keys_narrow_loop0 at h1
  have lits := loop_ind _ (fun (z : Bool × Usize) => m.literals.val.length - z.2.val)
    (fun z => z.1 = true → ∀ j (hz : j < z.2.val) (hl : j < m.literals.val.length), ∀ term,
      beamc_core.beam.etf.decode_etf (alloc.vec.Vec.deref (m.literals.val[j]'hl)) = ok (.Ok term) →
      LitOk term)
    (fun (y : alloc.vec.Vec beamc_core.beam.BeamInstr × Bool) => y.1 = m.code ∧ (y.2 = true →
      ∀ bytes ∈ m.literals.val, ∀ term,
      beamc_core.beam.etf.decode_etf (alloc.vec.Vec.deref bytes) = ok (.Ok term) →
      LitOk term)) ?_
    (true, 0#usize) (v, ok1) (fun _ j hz => absurd hz (by simp)) h1
  · obtain ⟨hv, litsOk⟩ := lits
    dsimp only at hv litsOk
    subst hv
    unfold BeamcCore.Lift.ssa.program.module_literals_keys_narrow_loop1 at h
    have code := loop_ind _ (fun (z : Bool × Usize) => m.code.val.length - z.2.val)
      (fun z => z.1 = true → ok1 = true ∧ ∀ j (hz : j < z.2.val) (hl : j < m.code.val.length),
        BeamcCore.Lift.ssa.program.select_keys_narrow (m.code.val[j]'hl) = ok true ∧
        BeamcCore.Lift.ssa.program.tagged_arity_narrow (m.code.val[j]'hl) = ok true)
      (fun y => y = true → ok1 = true ∧ ∀ ins ∈ m.code.val,
        BeamcCore.Lift.ssa.program.select_keys_narrow ins = ok true ∧
        BeamcCore.Lift.ssa.program.tagged_arity_narrow ins = ok true) ?_
      (ok1, 0#usize) true (fun h0 => ⟨h0, fun j hz => absurd hz (by simp)⟩) h rfl
    · obtain ⟨h0, all⟩ := code
      exact ⟨litsOk h0, all⟩
    rintro ⟨okc, k⟩ hinv
    dsimp only at hinv
    dsimp only
    simp only [BeamcCore.Lift.ssa.program.module_literals_keys_narrow_loop1.body]
    constructor
    · intro y hy hyt
      split at hy
      · obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
        obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
        obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
        obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
        cases Result.ok_injective hy
      · rename_i hge
        rw [vec_lt] at hge
        have hy' := Result.ok_injective hy
        simp only [done.injEq] at hy'
        subst hy'
        obtain ⟨h0, all⟩ := hinv hyt
        refine ⟨h0, fun ins hins => ?_⟩
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hins
        exact all j (by omega) hj
    · intro x' hx
      split at hx
      · rename_i hlt
        rw [vec_lt] at hlt
        obtain ⟨bi, hbi, hx⟩ := (bind_eq_ok _ _ _).mp hx
        obtain ⟨b, hb, hx⟩ := (bind_eq_ok _ _ _).mp hx
        obtain ⟨b1, hb1, hx⟩ := (bind_eq_ok _ _ _).mp hx
        obtain ⟨k1, hk1, hx⟩ := (bind_eq_ok _ _ _).mp hx
        have hk1v := add1_ok _ _ hk1
        have hx' := Result.ok_injective hx
        simp only [cont.injEq] at hx'
        subst hx'
        refine ⟨fun hok => ?_, by dsimp only; omega⟩
        dsimp only at hok
        simp only [Bool.and_eq_true] at hok
        obtain ⟨h0, all⟩ := hinv hok.1.1
        obtain ⟨_, hbiv⟩ := vec_index_ok hbi
        refine ⟨h0, fun j hz hl => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp (hk1v ▸ hz) with hz | rfl
        · exact all j hz hl
        · rw [← hbiv]
          rw [hok.1.2] at hb
          rw [hok.2] at hb1
          exact ⟨hb, hb1⟩
      · cases Result.ok_injective hx
  rintro ⟨okl, k⟩ hinv
  dsimp only at hinv
  dsimp only
  simp only [BeamcCore.Lift.ssa.program.module_literals_keys_narrow_loop0.body]
  constructor
  · intro y hy
    split at hy
    · obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
      obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
      obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
      obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
      cases Result.ok_injective hy
    · rename_i hge
      rw [vec_lt] at hge
      have hy' := Result.ok_injective hy
      simp only [done.injEq] at hy'
      subst hy'
      refine ⟨rfl, fun hyt bytes hb => ?_⟩
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hb
      exact hinv hyt j (by omega) hj
  · intro x' hx
    split at hx
    · rename_i hlt
      rw [vec_lt] at hlt
      obtain ⟨lv, hlv, hx⟩ := (bind_eq_ok _ _ _).mp hx
      obtain ⟨r, hr, hx⟩ := (bind_eq_ok _ _ _).mp hx
      obtain ⟨b, hb, hx⟩ := (bind_eq_ok _ _ _).mp hx
      obtain ⟨k1, hk1, hx⟩ := (bind_eq_ok _ _ _).mp hx
      have hk1v := add1_ok _ _ hk1
      have hx' := Result.ok_injective hx
      simp only [cont.injEq] at hx'
      subst hx'
      refine ⟨fun hok j hz hl term dec => ?_, by dsimp only; omega⟩
      dsimp only at hok hz
      simp only [Bool.and_eq_true] at hok
      obtain ⟨_, hlvv⟩ := vec_index_ok hlv
      rcases Nat.lt_succ_iff_lt_or_eq.mp (hk1v ▸ hz) with hz | rfl
      · exact hinv hok.1 j hz hl term dec
      · rw [← hlvv] at dec
        rw [dec] at hr
        cases Result.ok_injective hr
        rw [hok.2] at hb
        obtain ⟨b1, hb1, hb⟩ := (bind_eq_ok _ _ _).mp hb
        cases b1
        · simp at hb
        · exact ⟨record_free_true hb1, literal_shapes_true hb⟩
    · cases Result.ok_injective hx

theorem first_wide_literal_module_ok {prog : BeamcCore.Lift.beam.BeamProgram} {w : Usize}
    (h : BeamcCore.Lift.ssa.program.first_wide_literal_module prog = ok w)
    (ge : prog.modules.val.length ≤ w.val) :
    ∀ m ∈ prog.modules.val, ModuleNarrow m ∧ BeamcCore.Lift.ssa.program.module_labels_not_try m = ok true := by
  unfold BeamcCore.Lift.ssa.program.first_wide_literal_module
    BeamcCore.Lift.ssa.program.first_wide_literal_module_loop at h
  dsimp only at h
  have key := loop_ind _ (fun (z : Usize × Usize) => prog.modules.val.length - z.2.val)
    (fun z => z.1.val ≤ prog.modules.val.length ∧ (z.1.val = prog.modules.val.length →
      ∀ i (hi : i < prog.modules.val.length), i < z.2.val → ModuleNarrow (prog.modules.val[i]'hi) ∧
        BeamcCore.Lift.ssa.program.module_labels_not_try (prog.modules.val[i]'hi) = ok true))
    (fun r : Usize => r.val ≤ prog.modules.val.length ∧ (r.val = prog.modules.val.length →
      ∀ i (hi : i < prog.modules.val.length), ModuleNarrow (prog.modules.val[i]'hi) ∧
        BeamcCore.Lift.ssa.program.module_labels_not_try (prog.modules.val[i]'hi) = ok true)) ?_
    (alloc.vec.Vec.len prog.modules, 0#usize) w
    ⟨by simp [alloc.vec.Vec.len], fun _ i _ lt => absurd lt (by simp)⟩ h
  · intro m hm
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hm
    obtain ⟨le, all⟩ := key
    exact all (by omega) i hi
  rintro ⟨bad, i⟩ ⟨le, held⟩
  dsimp only at le held ⊢
  simp only [BeamcCore.Lift.ssa.program.first_wide_literal_module_loop.body]
  constructor
  · intro y hy
    refine ⟨?_, fun yEq => ?_⟩
    · split at hy
      · split at hy
        · obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
          obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
          obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
          obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
          cases Result.ok_injective hy
        · cases Result.ok_injective hy; exact le
      · cases Result.ok_injective hy; exact le
    split at hy
    · rename_i same
      split at hy
      · obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
        obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
        obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
        obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
        cases Result.ok_injective hy
      · rename_i ge'
        rw [vec_lt] at ge'
        have hy' := Result.ok_injective hy
        simp only [done.injEq] at hy'
        subst hy'
        intro i' hi'
        exact held yEq i' hi' (by omega)
    · rename_i notSame
      have hy' := Result.ok_injective hy
      simp only [done.injEq] at hy'
      subst hy'
      have : bad.val ≠ prog.modules.val.length := by
        intro e; apply notSame; apply UScalar.eq_of_val_eq; simp [alloc.vec.Vec.len, e]
      exact absurd yEq this
  · intro x' hx
    split at hx
    · rename_i same
      have bv : bad.val = prog.modules.val.length := by
        rw [same]; simp [alloc.vec.Vec.len]
      split at hx
      · rename_i lt
        rw [vec_lt] at lt
        obtain ⟨bm, hbm, hx⟩ := (bind_eq_ok _ _ _).mp hx
        obtain ⟨_, hbmv⟩ := vec_index_ok hbm
        obtain ⟨b, hb, hx⟩ := (bind_eq_ok _ _ _).mp hx
        obtain ⟨bad1, hbad1, hx⟩ := (bind_eq_ok _ _ _).mp hx
        obtain ⟨i3, hi3, hx⟩ := (bind_eq_ok _ _ _).mp hx
        have iv := add1_ok _ _ hi3
        have hx' := Result.ok_injective hx
        simp only [cont.injEq] at hx'
        subst hx'
        refine ⟨?_, by dsimp only; omega⟩
        have stop : bad1 = i → (bad1.val ≤ prog.modules.val.length ∧
            (bad1.val = prog.modules.val.length → ∀ i' (hi' : i' < prog.modules.val.length), i' < i3.val →
              ModuleNarrow (prog.modules.val[i']'hi') ∧
              BeamcCore.Lift.ssa.program.module_labels_not_try (prog.modules.val[i']'hi') = ok true)) := by
          intro e; subst e
          exact ⟨by omega, fun e => absurd e (by omega)⟩
        cases b
        · simp only [Bool.false_eq_true, ↓reduceIte] at hbad1
          exact stop (Result.ok_injective hbad1).symm
        · simp only [↓reduceIte] at hbad1
          obtain ⟨b1, hb1, hbad1⟩ := (bind_eq_ok _ _ _).mp hbad1
          cases b1
          · simp only [Bool.false_eq_true, ↓reduceIte] at hbad1
            exact stop (Result.ok_injective hbad1).symm
          simp only [↓reduceIte] at hbad1
          cases Result.ok_injective hbad1
          refine ⟨le, fun e i' hi' lt2 => ?_⟩
          rcases Nat.lt_or_ge i' i.val with l | g
          · exact held e i' hi' l
          · try dsimp only at lt2
            try dsimp only at e
            have e2 : i' = i.val := by omega
            subst e2
            rw [← hbmv]
            exact ⟨module_literals_keys_narrow_true hb, hb1⟩
      · cases Result.ok_injective hx
    · cases Result.ok_injective hx

/-! ### The literal pool (the literal-move switch) -/

private theorem sidx_eq' {α} {s : Slice α} {i : Usize} (hi : i.val < s.val.length) :
    Slice.index_usize s i = ok s.val[i.val] := by
  rw [Slice.index_usize, show s[i]? = s.val[i.val]? from rfl, List.getElem?_eq_getElem hi]
  try rfl

private theorem cast_u32_usize' (x : U32) : (UScalar.cast .Usize x).val = x.val := by
  have := x.hBounds
  rw [UScalar.cast_val_eq]
  rcases System.Platform.numBits_eq with bits | bits <;>
    simp only [UScalarTy.Usize_numBits_eq, UScalarTy.U32_numBits_eq, bits] at * <;> omega

/-- `ids_below`: every id names an earlier pool node. -/
theorem ids_below_true {ids : Slice U32} {k : Usize}
    (h : BeamcCore.Lift.ssa.program.ids_below ids k = ok true) : ∀ id ∈ ids.val, id.val < k.val := by
  unfold BeamcCore.Lift.ssa.program.ids_below BeamcCore.Lift.ssa.program.ids_below_loop at h
  have done := loop_ind _ (fun (z : Bool × Usize) => ids.val.length - z.2.val)
    (fun z => z.1 = true → ∀ j (hz : j < z.2.val) (hj : j < ids.val.length), (ids.val[j]'hj).val < k.val)
    (fun y => y = true → ∀ id ∈ ids.val, id.val < k.val) ?_
    (true, 0#usize) true (fun _ j hz => absurd hz (by simp)) h rfl
  · exact done
  rintro ⟨all, j⟩ hinv
  dsimp only at hinv
  dsimp only
  simp only [BeamcCore.Lift.ssa.program.ids_below_loop.body]
  constructor
  · intro y hy hyt
    split at hy
    · obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
      obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
      obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
      obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
      cases Result.ok_injective hy
    · rename_i hge
      have hge' : ids.val.length ≤ j.val := by
        have : ¬ j.val < (Slice.len ids).val := hge
        simp [Slice.len] at this; omega
      have hy' := Result.ok_injective hy
      simp only [done.injEq] at hy'
      subst hy'
      intro id mem
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem mem
      exact hinv hyt i (by omega) hi
  · intro x' hx
    split at hx
    · rename_i hlt
      have hlt' : j.val < ids.val.length := by
        have : j.val < (Slice.len ids).val := hlt
        simpa [Slice.len] using this
      rw [sidx_eq' hlt', bind_ok] at hx
      simp only [lift, bind_ok] at hx
      obtain ⟨all1, hall1, hx⟩ := (bind_eq_ok _ _ _).mp hx
      obtain ⟨j1, hj1, hx⟩ := (bind_eq_ok _ _ _).mp hx
      have hj1v := add1_ok _ _ hj1
      have hx' := Result.ok_injective hx
      simp only [cont.injEq] at hx'
      subst hx'
      refine ⟨fun hok i hz hi => ?_, by dsimp only; omega⟩
      dsimp only at hok hz
      split at hall1
      · cases Result.ok_injective hall1; cases hok
      · rename_i notGe
        cases Result.ok_injective hall1
        rcases Nat.lt_succ_iff_lt_or_eq.mp (hj1v ▸ hz) with hz | rfl
        · exact hinv hok i hz hi
        · have : ¬ k.val ≤ (UScalar.cast .Usize (ids.val[j.val]'hlt')).val := notGe
          rw [cast_u32_usize'] at this
          omega
    · cases Result.ok_injective hx

/-- `pool_node_narrow`: the node is one `CoreToFullSsa.PoolNodeOk` accepts at its index. -/
theorem pool_node_narrow_true {core : ssa.SsaProgram} {node : ssa.LitNode} {k : Usize}
    (h : BeamcCore.Lift.ssa.program.pool_node_narrow core node k = ok true) :
    BeamcProofs.Opt.Extracted.CoreToFullSsa.PoolNodeOk node k.val := by
  have dv : ∀ (v : alloc.vec.Vec U32), (alloc.vec.Vec.deref v).val = v.val := fun v => by
    show (Slice.from v.val v.property).val = v.val
    rw [Slice.from_val]
  cases node with
  | Tuple ids =>
    simp only [BeamcCore.Lift.ssa.program.pool_node_narrow] at h
    have := ids_below_true h
    rw [dv] at this
    exact this
  | Cons head tail =>
    simp only [BeamcCore.Lift.ssa.program.pool_node_narrow, lift, bind_ok] at h
    split at h
    · rename_i lt
      have lt' : ¬ ¬ (UScalar.cast .Usize head).val < k.val := fun n => n lt
      have hv := of_decide_eq_true (Result.ok_injective h)
      have hv' : (UScalar.cast .Usize tail).val < k.val := hv
      rw [cast_u32_usize'] at hv'
      have lt'' : (UScalar.cast .Usize head).val < k.val := lt
      rw [cast_u32_usize'] at lt''
      exact ⟨lt'', hv'⟩
    · cases Result.ok_injective h
  | Binary bytes size =>
    simp only [BeamcCore.Lift.ssa.program.pool_node_narrow] at h
    obtain ⟨i3, hi3, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨i4, hi4, h⟩ := (bind_eq_ok _ _ _).mp h
    have le := of_decide_eq_true (Result.ok_injective h)
    have c3 : i3.val = bytes.val.length := by
      simp only [lift, ok.injEq] at hi3
      rw [← hi3]
      exact cast_len_val bytes
    have c4 : i4.val = i3.val * 8 := by
      have e := UScalar.mul_equiv i3 8#u64
      have h' : UScalar.mul i3 8#u64 = ok i4 := hi4
      rw [h'] at e; simp at e; exact e.2.1
    change size.val ≤ i4.val at le
    show size.val ≤ bytes.val.length * 8
    omega
  | Map keys values =>
    simp only [BeamcCore.Lift.ssa.program.pool_node_narrow] at h
    split at h
    · rename_i same
      obtain ⟨b, hb, h⟩ := (bind_eq_ok _ _ _).mp h
      cases b
      · cases Result.ok_injective h
      · simp only [↓reduceIte] at h
        have lens : keys.val.length = values.val.length := by
          have := congrArg UScalar.val same
          simpa [alloc.vec.Vec.len] using this
        have ks := ids_below_true hb
        have vs := ids_below_true h
        rw [dv] at ks vs
        exact ⟨lens, ks, vs⟩
    · cases Result.ok_injective h
  | NativeRecord _ _ _ _ _ =>
    simp only [BeamcCore.Lift.ssa.program.pool_node_narrow] at h
    cases Result.ok_injective h
  | Small _ => trivial
  | BigInt _ _ => trivial
  | Atom _ => trivial
  | Nil => trivial
  | FloatBits _ => trivial
  | ExternalFun _ _ _ => trivial

/-- `first_wide_pool_node`: every pool node passes `pool_node_narrow` at its index, read through
any property `P` the node check implies. -/
theorem first_wide_pool_node_all {core : ssa.SsaProgram} {p : Usize}
    (P : ssa.LitNode → Nat → Prop)
    (hP : ∀ {node : ssa.LitNode} {k : Usize},
      BeamcCore.Lift.ssa.program.pool_node_narrow core node k = ok true → P node k.val)
    (h : BeamcCore.Lift.ssa.program.first_wide_pool_node core = ok p)
    (ge : core.literals.val.length ≤ p.val) :
    ∀ k (hk : k < core.literals.val.length),
      P core.literals.val[k] k ∧ ∃ k' : Usize, k'.val = k ∧
        BeamcCore.Lift.ssa.program.map_keys_distinct (alloc.vec.Vec.deref core.literals) k' = ok true := by
  unfold BeamcCore.Lift.ssa.program.first_wide_pool_node
    BeamcCore.Lift.ssa.program.first_wide_pool_node_loop at h
  dsimp only at h
  have key := loop_ind _ (fun (z : Usize × Usize) => core.literals.val.length - z.2.val)
    (fun z => z.1.val ≤ core.literals.val.length ∧ (z.1.val = core.literals.val.length →
      ∀ i (hi : i < core.literals.val.length), i < z.2.val →
        P (core.literals.val[i]'hi) i ∧ ∃ k' : Usize, k'.val = i ∧
          BeamcCore.Lift.ssa.program.map_keys_distinct (alloc.vec.Vec.deref core.literals) k' = ok true))
    (fun r : Usize => r.val ≤ core.literals.val.length ∧ (r.val = core.literals.val.length →
      ∀ i (hi : i < core.literals.val.length),
        P (core.literals.val[i]'hi) i ∧ ∃ k' : Usize, k'.val = i ∧
          BeamcCore.Lift.ssa.program.map_keys_distinct (alloc.vec.Vec.deref core.literals) k' = ok true)) ?_
    (alloc.vec.Vec.len core.literals, 0#usize) p
    ⟨by simp [alloc.vec.Vec.len], fun _ i _ lt => absurd lt (by simp)⟩ h
  · intro k hk
    obtain ⟨le, all⟩ := key
    exact all (by omega) k hk
  rintro ⟨bad, i⟩ ⟨le, held⟩
  dsimp only at le held ⊢
  simp only [BeamcCore.Lift.ssa.program.first_wide_pool_node_loop.body]
  constructor
  · intro y hy
    split at hy
    · obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
      obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
      cases Result.ok_injective hy
    · rename_i ge'
      rw [vec_lt] at ge'
      have hy' := Result.ok_injective hy
      simp only [done.injEq] at hy'
      subst hy'
      exact ⟨le, fun yEq i' hi' => held yEq i' hi' (by omega)⟩
  · intro x' hx
    split at hx
    · rename_i lt
      rw [vec_lt] at lt
      obtain ⟨bad1, hbad1, hx⟩ := (bind_eq_ok _ _ _).mp hx
      obtain ⟨i1, hi1, hx⟩ := (bind_eq_ok _ _ _).mp hx
      have hi1v := add1_ok _ _ hi1
      have hx' := Result.ok_injective hx
      simp only [cont.injEq] at hx'
      subst hx'
      split at hbad1
      · rename_i same
        have bv : bad.val = core.literals.val.length := by
          rw [same]; simp [alloc.vec.Vec.len]
        obtain ⟨ln, hln, hbad1⟩ := (bind_eq_ok _ _ _).mp hbad1
        obtain ⟨_, hlnv⟩ := vec_index_ok hln
        obtain ⟨b, hb, hbad1⟩ := (bind_eq_ok _ _ _).mp hbad1
        cases b
        · simp only [Bool.false_eq_true, ↓reduceIte] at hbad1
          cases Result.ok_injective hbad1
          refine ⟨⟨by dsimp only; omega, fun e => absurd e (by dsimp only; omega)⟩, by dsimp only; omega⟩
        · simp only [↓reduceIte] at hbad1
          obtain ⟨b1, hb1, hbad1⟩ := (bind_eq_ok _ _ _).mp hbad1
          cases b1
          · simp only [Bool.false_eq_true, ↓reduceIte] at hbad1
            cases Result.ok_injective hbad1
            refine ⟨⟨by dsimp only; omega, fun e => absurd e (by dsimp only; omega)⟩, by dsimp only; omega⟩
          · simp only [↓reduceIte] at hbad1
            cases Result.ok_injective hbad1
            refine ⟨⟨by dsimp only; omega, fun _ i' hi' hz => ?_⟩, by dsimp only; omega⟩
            dsimp only at hz
            rcases Nat.lt_succ_iff_lt_or_eq.mp (hi1v ▸ hz) with hz | rfl
            · exact held bv i' hi' hz
            · have nb := hP hb
              rw [hlnv] at nb
              exact ⟨nb, i, rfl, hb1⟩
      · rename_i notSame
        cases Result.ok_injective hbad1
        refine ⟨⟨le, fun e => absurd e ?_⟩, by dsimp only; omega⟩
        intro e; apply notSame; apply UScalar.eq_of_val_eq; simp [alloc.vec.Vec.len, e]
    · cases Result.ok_injective hx

/-- `first_wide_pool_node`: every pool node passes `pool_node_narrow` at its index. -/
theorem first_wide_pool_node_ok {core : ssa.SsaProgram} {p : Usize}
    (h : BeamcCore.Lift.ssa.program.first_wide_pool_node core = ok p)
    (ge : core.literals.val.length ≤ p.val) :
    ∀ k (hk : k < core.literals.val.length),
      BeamcProofs.Opt.Extracted.CoreToFullSsa.PoolNodeOk core.literals.val[k] k :=
  fun k hk => (first_wide_pool_node_all _ (fun hb => pool_node_narrow_true hb) h ge k hk).1

/-- What `first_wide_pool_node` checks of pool node `k`: `pool_node_narrow` (`PoolNodeOk`) and, for a
map, `map_keys_distinct`. -/
def PoolChecked (core : ssa.SsaProgram) (k : Nat) (hk : k < core.literals.val.length) : Prop :=
  BeamcProofs.Opt.Extracted.CoreToFullSsa.PoolNodeOk core.literals.val[k] k ∧
    ∃ k' : Usize, k'.val = k ∧
      BeamcCore.Lift.ssa.program.map_keys_distinct (alloc.vec.Vec.deref core.literals) k' = ok true

/-- `first_wide_pool_node`: every pool node passes `pool_node_narrow` and `map_keys_distinct` at
its index. -/
theorem first_wide_pool_node_checked {core : ssa.SsaProgram} {p : Usize}
    (h : BeamcCore.Lift.ssa.program.first_wide_pool_node core = ok p)
    (ge : core.literals.val.length ≤ p.val) :
    ∀ k (hk : k < core.literals.val.length), PoolChecked core k hk :=
  fun k hk => first_wide_pool_node_all _ (fun hb => pool_node_narrow_true hb) h ge k hk

/-- **LIT-POOL-NO-APPLY-FUN**: a pool node is not the export fun `fun erlang:apply/2,3`
(`RowSem.applyFun` has no successor for it, APPLY-VIA-CALLFUN-MACH). -/
def NoApplyFun (core : ssa.SsaProgram) (node : ssa.LitNode) : Prop :=
  ∀ m f a, node = .ExternalFun m f a →
    ¬ ((alloc.vec.Vec.deref core.atom_table).val[m.val]? = some "erlang" ∧
       (alloc.vec.Vec.deref core.atom_table).val[f.val]? = some "apply" ∧
       (a.val = 2 ∨ a.val = 3))

/-- `pool_node_narrow` keeps no `fun erlang:apply/2,3`. -/
theorem pool_node_narrow_no_apply {core : ssa.SsaProgram} {node : ssa.LitNode} {k : Usize}
    (h : BeamcCore.Lift.ssa.program.pool_node_narrow core node k = ok true) :
    NoApplyFun core node := by
  rintro m f a rfl
  simp only [BeamcCore.Lift.ssa.program.pool_node_narrow,
    BeamcCore.Lift.ssa.program.pool_fun_narrow, lift, bind_ok] at h
  obtain ⟨b, hb, h⟩ := (bind_eq_ok _ _ _).mp h
  cases b
  · have := Narrow.apply_bif_false hb
    rw [cast_u32_usize'] at this
    exact this
  · simp only [↓reduceIte] at h
    cases Result.ok_injective h

/-- `refused_instr` keeps a `ConstLiteral` only into a `Term` value of a pool node. -/
theorem kept_literal {core : ssa.SsaProgram} {vt : Slice ssa.ValType} {d : ssa.ValId} {id : U32}
    (h : Narrow.Kept core vt (.ConstLiteral d id)) :
    vt.val[d.val]? = some .Term ∧ id.val < core.literals.val.length := by
  unfold Narrow.Kept BeamcCore.Lift.ssa.program.refused_instr at h
  simp only [lift, bind_ok] at h
  split at h
  · rename_i lt
    have lt' : d.val < vt.val.length := by
      have h' : (UScalar.cast .Usize d).val < (Slice.len vt).val := lt
      rw [cast_u32_usize'] at h'; simpa [Slice.len] using h'
    split at h
    · rename_i litLt
      have litLt' : id.val < core.literals.val.length := by
        have h' : (UScalar.cast .Usize id).val < (alloc.vec.Vec.len core.literals).val := litLt
        rw [cast_u32_usize'] at h'; simpa [alloc.vec.Vec.len] using h'
      have cv : (UScalar.cast .Usize d).val = d.val := cast_u32_usize' d
      rw [sidx_eq' (by rw [cv]; exact lt'), bind_ok] at h
      refine ⟨?_, litLt'⟩
      rw [show vt.val[d.val]? = vt.val[(UScalar.cast .Usize d).val]? by rw [cv]]
      rw [List.getElem?_eq_getElem (by rw [cv]; exact lt')]
      split at h <;> simp_all
    · cases Result.ok_injective h
  · cases Result.ok_injective h

/-! ### The facts from `check_narrow` -/

theorem modules_labels_of_narrow {prog : BeamcCore.Lift.beam.BeamProgram} {core : ssa.SsaProgram}
    (h : BeamcCore.Lift.ssa.program.check_narrow prog core true = ok (.Ok ())) :
    ∀ m ∈ prog.modules.val, ModuleNarrow m ∧ BeamcCore.Lift.ssa.program.module_labels_not_try m = ok true := by
  obtain ⟨_, _, _, _, _, _, _, _, n, hn, nge, -⟩ := Narrow.check_narrow_ok' h
  exact first_wide_literal_module_ok hn nge

theorem modules_of_narrow {prog : BeamcCore.Lift.beam.BeamProgram} {core : ssa.SsaProgram}
    (h : BeamcCore.Lift.ssa.program.check_narrow prog core true = ok (.Ok ())) :
    ∀ m ∈ prog.modules.val, ModuleNarrow m :=
  fun m hm => (modules_labels_of_narrow h m hm).1

theorem recordFreeLiterals_of_narrow {prog : BeamcCore.Lift.beam.BeamProgram} {core : ssa.SsaProgram}
    (h : BeamcCore.Lift.ssa.program.check_narrow prog core true = ok (.Ok ())) :
    RecordFreeLiterals prog :=
  fun m hm bytes hb term dec => ((modules_of_narrow h m hm).1 bytes hb term dec).1

/-- The literal scan of `check_narrow`: every decoded chunk is `LitOk`. -/
theorem literalScan_of_narrow {prog : BeamcCore.Lift.beam.BeamProgram} {core : ssa.SsaProgram}
    (h : BeamcCore.Lift.ssa.program.check_narrow prog core true = ok (.Ok ())) :
    ∀ m ∈ prog.modules.val, ∀ bytes ∈ m.literals.val, ∀ term,
      beamc_core.beam.etf.decode_etf (alloc.vec.Vec.deref bytes) = ok (.Ok term) → LitOk term :=
  fun m hm => (modules_of_narrow h m hm).1

theorem switchKeysOk_of_narrow {prog : BeamcCore.Lift.beam.BeamProgram} {core : ssa.SsaProgram}
    (h : BeamcCore.Lift.ssa.program.check_narrow prog core true = ok (.Ok ())) :
    SwitchKeysOk prog :=
  fun m hm ins hins => select_keys_narrow_true ((modules_of_narrow h m hm).2 ins hins).1

theorem taggedArityU32_of_narrow {prog : BeamcCore.Lift.beam.BeamProgram} {core : ssa.SsaProgram}
    (h : BeamcCore.Lift.ssa.program.check_narrow prog core true = ok (.Ok ())) :
    TaggedArityU32 prog :=
  fun m hm ins hins => tagged_arity_narrow_true ((modules_of_narrow h m hm).2 ins hins).2

/-! ### `LABEL-NOT-TRY` -/

/-- `line` / `executable_line` / `debug_line`: what the lifter passes over between a `label` and
what it labels (`source_marker`). -/
def SourceMarker (op : U16) : Prop :=
  op = beamc_core.beam.opcodes.OP_LINE ∨ op = beamc_core.beam.opcodes.OP_EXECUTABLE_LINE ∨
    op = beamc_core.beam.opcodes.OP_DEBUG_LINE

instance : DecidablePred SourceMarker := fun op => by unfold SourceMarker; infer_instance

theorem source_marker_eq (op : U16) :
    BeamcCore.Lift.ssa.program.source_marker op = ok (decide (SourceMarker op)) := by
  unfold BeamcCore.Lift.ssa.program.source_marker
  by_cases h1 : op = beamc_core.beam.opcodes.OP_LINE
  · simp [h1, SourceMarker]
  · by_cases h2 : op = beamc_core.beam.opcodes.OP_EXECUTABLE_LINE
    · simp [h1, h2, SourceMarker]
    · simp [h1, h2, SourceMarker]

/-- Label `L` of module `m` opens a try landing: a `label [L]` at `k` whose first instruction after
it, skipping source markers, is `try_case` (the only source of `GetException`). -/
def TryLanding (m : beamc_core.beam.BeamModule) (L : Nat) : Prop :=
  ∃ (k j : Nat) (lab tc : beamc_core.beam.BeamInstr) (w : U64),
    m.code.val[k]? = some lab ∧ lab.opcode = beamc_core.beam.opcodes.OP_LABEL ∧
    lab.args.val = [.Unsigned w] ∧ w.val = L ∧ k < j ∧
    (∀ i (hi : i < m.code.val.length), k < i → i < j → SourceMarker (m.code.val[i]'hi).opcode) ∧
    m.code.val[j]? = some tc ∧ tc.opcode = beamc_core.beam.opcodes.OP_TRY_CASE

/-- **`TRY-CASE-AT-LANDING`**: every `try_case` opens a landing, its first instruction before it,
skipping source markers, being a `label`. -/
def TryCaseAtLanding (beam : BeamcCore.Lift.beam.BeamProgram) : Prop :=
  ∀ m ∈ beam.modules.val, ∀ (j : Nat) (tc : beamc_core.beam.BeamInstr), m.code.val[j]? = some tc →
    tc.opcode = beamc_core.beam.opcodes.OP_TRY_CASE →
    ∃ k lab, k < j ∧ m.code.val[k]? = some lab ∧ lab.opcode = beamc_core.beam.opcodes.OP_LABEL ∧
      ∀ i (hi : i < m.code.val.length), k < i → i < j → SourceMarker (m.code.val[i]'hi).opcode

/-- **`LABEL-NOT-TRY`**: no instruction other than `try` and `jump` names a try landing, in its
operands or their lists. -/
def LabelNotTry (beam : BeamcCore.Lift.beam.BeamProgram) : Prop :=
  ∀ m ∈ beam.modules.val, ∀ ins ∈ m.code.val, ins.opcode ≠ beamc_core.beam.opcodes.OP_TRY →
    ins.opcode ≠ beamc_core.beam.opcodes.OP_JUMP → ∀ L : U32,
      (.Label L ∈ ins.args.val ∨ ∃ items, .List items ∈ ins.args.val ∧ .Label L ∈ items.val) →
      ¬ TryLanding m L.val

private theorem slice_lt {α} (k : Usize) (s : Slice α) : (k < Slice.len s) ↔ k.val < s.val.length := by
  change k.val < (Slice.len s).val ↔ _
  simp [Slice.len]

private theorem label_number_of {lab : beamc_core.beam.BeamInstr} {w : U64}
    (op : lab.opcode = beamc_core.beam.opcodes.OP_LABEL) (args : lab.args.val = [.Unsigned w]) :
    BeamcCore.Lift.ssa.program.label_number lab = ok (some w) := by
  unfold BeamcCore.Lift.ssa.program.label_number
  have len1 : alloc.vec.Vec.len lab.args = 1#usize := by
    apply UScalar.eq_of_val_eq; simp [alloc.vec.Vec.len, args]
  have idx := BeamcProofs.Sim.BeamToSsa.LiftRegisters.indexed_of_getElem? lab.args 0#usize
    (.Unsigned w) (by simp [args])
  rw [if_pos op, if_pos len1, idx, bind_ok]

/-- The skip loop of `opens_try_landing` stops at the first instruction from `z` on that is not a
`line` / `executable_line`. -/
private theorem skip_loop {code : Slice beamc_core.beam.BeamInstr} {j : Usize}
    (hj : j.val < code.val.length)
    (notLine : ¬ SourceMarker (code.val[j.val]'hj).opcode) :
    ∀ (n : Nat) (z : Usize), j.val - z.val = n → z.val ≤ j.val →
      (∀ i (hi : i < code.val.length), z.val ≤ i → i < j.val → SourceMarker (code.val[i]'hi).opcode) →
      BeamcCore.Lift.ssa.program.opens_try_landing_loop code z = ok j := by
  intro n
  induction n with
  | zero =>
    intro z hn hz _
    have e : z = j := UScalar.eq_of_val_eq (by omega)
    subst e
    unfold BeamcCore.Lift.ssa.program.opens_try_landing_loop
    rw [loop.eq_1]
    simp only [BeamcCore.Lift.ssa.program.opens_try_landing_loop.body]
    have lt : z < Slice.len code := (slice_lt _ _).mpr hj
    have idx : Slice.index_usize code z = ok (code.val[z.val]'hj) := by
      unfold Slice.index_usize
      have : code[z]? = code.val[z.val]? := rfl
      rw [this, List.getElem?_eq_getElem hj]
    simp only [if_pos lt, idx, bind_ok, source_marker_eq, decide_eq_false notLine,
      Bool.false_eq_true, ↓reduceIte]
    try rfl
  | succ n ih =>
    intro z hn hz lines
    have lt : z.val < j.val := by omega
    have zl : z.val < code.val.length := by omega
    have marker := lines z.val zl (le_refl _) lt
    unfold BeamcCore.Lift.ssa.program.opens_try_landing_loop
    rw [loop.eq_1]
    simp only [BeamcCore.Lift.ssa.program.opens_try_landing_loop.body]
    have ltc : z < Slice.len code := (slice_lt _ _).mpr zl
    have idx : Slice.index_usize code z = ok (code.val[z.val]'zl) := by
      unfold Slice.index_usize
      have : code[z]? = code.val[z.val]? := rfl
      rw [this, List.getElem?_eq_getElem zl]
    obtain ⟨z1, hz1, -⟩ := (BeamcProofs.Ssa.spec_iff_ok _ _).1
      (Usize.add_spec (x := z) (y := 1#usize) (by have := code.property; scalar_tac))
    have hz1v := add1_ok _ _ hz1
    have ih1 := ih z1 (by omega) (by omega) (fun i hi l1 l2 => lines i hi (by omega) l2)
    unfold BeamcCore.Lift.ssa.program.opens_try_landing_loop at ih1
    simp only [if_pos ltc, idx, bind_ok, source_marker_eq, decide_eq_true marker, ↓reduceIte, hz1]
    first
      | exact ih1
      | (simp only [BeamcCore.Lift.ssa.program.opens_try_landing_loop.body, source_marker_eq, bind_ok] at ih1
         exact ih1)

/-- A try landing makes `opens_try_landing` answer `true` at its label. -/
private theorem opens_of_landing {code : Slice beamc_core.beam.BeamInstr} {k j : Nat} {tc : beamc_core.beam.BeamInstr}
    (kj : k < j) (lines : ∀ i (hi : i < code.val.length), k < i → i < j →
      SourceMarker (code.val[i]'hi).opcode)
    (atJ : code.val[j]? = some tc) (op : tc.opcode = beamc_core.beam.opcodes.OP_TRY_CASE)
    (kU : Usize) (hk : kU.val = k) :
    BeamcCore.Lift.ssa.program.opens_try_landing code kU = ok true := by
  have hjl : j < code.val.length := (List.getElem?_eq_some_iff.mp atJ).1
  have tcEq : code.val[j]'hjl = tc := Option.some.inj ((List.getElem?_eq_getElem hjl).symm.trans atJ)
  have jU : ∃ jU : Usize, jU.val = j := ⟨⟨BitVec.ofNat _ j⟩, by
    simp only [UScalar.val]; rw [BitVec.toNat_ofNat]; apply Nat.mod_eq_of_lt
    have := code.property; scalar_tac⟩
  obtain ⟨jU, hjU⟩ := jU
  subst hjU
  have notLine : ¬ SourceMarker (code.val[jU.val]'hjl).opcode := by
    rw [tcEq, op]
    unfold SourceMarker
    with_unfolding_all decide
  unfold BeamcCore.Lift.ssa.program.opens_try_landing
  obtain ⟨k1, hk1, -⟩ := (BeamcProofs.Ssa.spec_iff_ok _ _).1
    (Usize.add_spec (x := kU) (y := 1#usize) (by have := code.property; scalar_tac))
  have hk1v := add1_ok _ _ hk1
  have loopRun := skip_loop hjl notLine (jU.val - k1.val) k1 rfl (by omega)
    (fun i hi l1 l2 => lines i hi (by omega) l2)
  have ltc : jU < Slice.len code := (slice_lt _ _).mpr hjl
  have idx : Slice.index_usize code jU = ok (code.val[jU.val]'hjl) := by
    unfold Slice.index_usize
    have : code[jU]? = code.val[jU.val]? := rfl
    rw [this, List.getElem?_eq_getElem hjl]
  simp [hk1, bind_ok, loopRun, idx, tcEq, op, hjl]

/-- `try_landings` marks every in-range label that opens a try landing. -/
private theorem try_landings_marks {m : beamc_core.beam.BeamModule} {landing : alloc.vec.Vec Bool}
    (h : BeamcCore.Lift.ssa.program.try_landings m = ok landing) :
    ∀ (k : Nat) (hk : k < m.code.val.length) (kU : Usize) (l : U64), kU.val = k →
      BeamcCore.Lift.ssa.program.label_number (m.code.val[k]'hk) = ok (some l) →
      BeamcCore.Lift.ssa.program.opens_try_landing (alloc.vec.Vec.deref m.code) kU = ok true →
      ∀ (hl : l.val < landing.val.length), landing.val[l.val]'hl = true := by
  unfold BeamcCore.Lift.ssa.program.try_landings at h
  obtain ⟨⟨v, top⟩, h0, h⟩ := (bind_eq_ok _ _ _).mp h
  try dsimp only at h
  -- the first loop hands back `m.code`
  have hv : v = m.code := by
    unfold BeamcCore.Lift.ssa.program.try_landings_loop0 at h0
    have := loop_ind _ (fun (z : U64 × Usize) => m.code.val.length - z.2.val) (fun _ => True)
      (fun (y : alloc.vec.Vec beamc_core.beam.BeamInstr × U64) => y.1 = m.code) ?_ (0#u64, 0#usize) (v, top)
      trivial h0
    · exact this
    rintro ⟨t, i⟩ _
    simp only [BeamcCore.Lift.ssa.program.try_landings_loop0.body]
    constructor
    · intro y hy
      split at hy
      · obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
        obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
        obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
        obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
        cases Result.ok_injective hy
      · have hy' := Result.ok_injective hy
        simp only [done.injEq] at hy'
        subst hy'; rfl
    · intro x' hx
      split at hx
      · rename_i hlt
        rw [vec_lt] at hlt
        obtain ⟨_, -, hx⟩ := (bind_eq_ok _ _ _).mp hx
        obtain ⟨_, -, hx⟩ := (bind_eq_ok _ _ _).mp hx
        obtain ⟨_, -, hx⟩ := (bind_eq_ok _ _ _).mp hx
        obtain ⟨i2, hi2, hx⟩ := (bind_eq_ok _ _ _).mp hx
        have iv := add1_ok _ _ hi2
        have hx' := Result.ok_injective hx
        simp only [cont.injEq] at hx'
        subst hx'
        exact ⟨trivial, by dsimp only; omega⟩
      · cases Result.ok_injective hx
  subst hv
  obtain ⟨start, hstart, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨landing0, h1, h⟩ := (bind_eq_ok _ _ _).mp h
  unfold BeamcCore.Lift.ssa.program.try_landings_loop1 at h
  have key := loop_ind _ (fun (z : alloc.vec.Vec Bool × Usize) => m.code.val.length - z.2.val)
    (fun z => z.1.val.length = landing0.val.length ∧ ∀ (k : Nat) (hk : k < m.code.val.length) (kU : Usize) (l : U64),
      kU.val = k → k < z.2.val →
      BeamcCore.Lift.ssa.program.label_number (m.code.val[k]'hk) = ok (some l) →
      BeamcCore.Lift.ssa.program.opens_try_landing (alloc.vec.Vec.deref m.code) kU = ok true →
      ∀ (hl : l.val < z.1.val.length), z.1.val[l.val]'hl = true)
    (fun (y : alloc.vec.Vec Bool) => ∀ (k : Nat) (hk : k < m.code.val.length) (kU : Usize) (l : U64),
      kU.val = k →
      BeamcCore.Lift.ssa.program.label_number (m.code.val[k]'hk) = ok (some l) →
      BeamcCore.Lift.ssa.program.opens_try_landing (alloc.vec.Vec.deref m.code) kU = ok true →
      ∀ (hl : l.val < y.val.length), y.val[l.val]'hl = true) ?_
    (landing0, 0#usize) landing ⟨rfl, fun k _ _ _ _ hz => absurd hz (by simp)⟩ h
  · exact key
  rintro ⟨cur, k⟩ ⟨hlen, hinv⟩
  dsimp only at hlen hinv
  simp only [BeamcCore.Lift.ssa.program.try_landings_loop1.body]
  constructor
  · intro y hy
    split at hy
    · obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
      obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
      obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
      obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
      cases Result.ok_injective hy
    · rename_i hge
      rw [vec_lt] at hge
      have hy' := Result.ok_injective hy
      simp only [done.injEq] at hy'
      subst hy'
      intro k' hk' kU l hkU lab opens hl
      exact hinv k' hk' kU l hkU (by omega) lab opens hl
  · intro x' hx
    split at hx
    · rename_i hlt
      rw [vec_lt] at hlt
      obtain ⟨bi, hbi, hx⟩ := (bind_eq_ok _ _ _).mp hx
      obtain ⟨_, hbiv⟩ := vec_index_ok hbi
      obtain ⟨o, ho, hx⟩ := (bind_eq_ok _ _ _).mp hx
      obtain ⟨cur1, hcur1, hx⟩ := (bind_eq_ok _ _ _).mp hx
      obtain ⟨k1, hk1, hx⟩ := (bind_eq_ok _ _ _).mp hx
      have hk1v := add1_ok _ _ hk1
      have hx' := Result.ok_injective hx
      simp only [cont.injEq] at hx'
      subst hx'
      -- what the step does to the table
      have step : cur1.val.length = cur.val.length ∧
          (∀ (n : Nat) (hn : n < cur.val.length) (hn1 : n < cur1.val.length),
            cur.val[n]'hn = true → cur1.val[n]'hn1 = true) ∧
          (∀ l : U64, o = some l → BeamcCore.Lift.ssa.program.opens_try_landing (alloc.vec.Vec.deref m.code) k = ok true →
            ∀ (hl : l.val < cur1.val.length), cur1.val[l.val]'hl = true) := by
        cases o with
        | none =>
          cases Result.ok_injective hcur1
          exact ⟨rfl, fun _ _ _ h => h, fun l e => by cases e⟩
        | some l0 =>
          obtain ⟨i2, hi2, hcur1⟩ := (bind_eq_ok _ _ _).mp hcur1
          simp only [lift] at hi2
          cases Result.ok_injective hi2
          split at hcur1
          · rename_i lt0
            have lt0v : l0.val < cur.val.length := by
              have : l0.val < (UScalar.cast .U64 (alloc.vec.Vec.len cur)).val := lt0
              rwa [cast_len_val] at this
            obtain ⟨b, hb, hcur1⟩ := (bind_eq_ok _ _ _).mp hcur1
            cases b
            · simp only [Bool.false_eq_true, ↓reduceIte] at hcur1
              cases Result.ok_injective hcur1
              refine ⟨rfl, fun _ _ _ h => h, fun l e op' => ?_⟩
              cases Option.some.inj e
              cases Result.ok_injective (hb.symm.trans op')
            · simp only [↓reduceIte] at hcur1
              obtain ⟨i3, hi3, hcur1⟩ := (bind_eq_ok _ _ _).mp hcur1
              simp only [lift] at hi3
              cases Result.ok_injective hi3
              obtain ⟨⟨_, back⟩, hmut, hcur1⟩ := (bind_eq_ok _ _ _).mp hcur1
              try dsimp only at hcur1
              cases Result.ok_injective hcur1
              obtain ⟨_, hset⟩ := BeamcProofs.Lift.AtomTable.vec_index_mut_ok hmut
              have castv : (UScalar.cast .Usize l0).val = l0.val := by
                rw [UScalar.cast_val_eq]; apply Nat.mod_eq_of_lt
                have := cur.property; scalar_tac
              have hs := hset true
              simp only at hs
              rw [castv] at hs
              refine ⟨by rw [hs]; simp, fun n hn hn1 h => ?_, fun l e _ hl => ?_⟩
              · simp only [hs, List.getElem_set]; split <;> simp_all
              · cases Option.some.inj e
                simp [hs]
          · rename_i ge0
            cases Result.ok_injective hcur1
            refine ⟨rfl, fun _ _ _ h => h, fun l e _ hl => ?_⟩
            cases Option.some.inj e
            exfalso; apply ge0
            change l0.val < (UScalar.cast .U64 (alloc.vec.Vec.len cur)).val
            rw [cast_len_val]; exact hl
      obtain ⟨slen, keep, mark⟩ := step
      refine ⟨⟨by dsimp only; rw [slen, hlen], fun k' hk' kU l hkU hz lab opens hl => ?_⟩, by dsimp only; omega⟩
      dsimp only at hz hl ⊢
      rcases Nat.lt_succ_iff_lt_or_eq.mp (hk1v ▸ hz) with hz | rfl
      · exact keep _ (by rw [← slen]; exact hl) hl (hinv k' hk' kU l hkU hz lab opens (by rw [← slen]; exact hl))
      · have ek : kU = k := UScalar.eq_of_val_eq hkU
        subst ek
        rw [hbiv] at ho
        rw [lab] at ho
        exact mark l (Result.ok_injective ho).symm opens hl
    · cases Result.ok_injective hx

/-- `label_not_landing` answering `true` on a label: it is in the table and unmarked. -/
private theorem label_not_landing_label {landing : Slice Bool} {L : U32}
    (h : BeamcCore.Lift.ssa.program.label_not_landing landing (.Label L) = ok true) :
    ∃ hl : L.val < landing.val.length, landing.val[L.val]'hl = false := by
  unfold BeamcCore.Lift.ssa.program.label_not_landing at h
  obtain ⟨i, hi, h⟩ := (bind_eq_ok _ _ _).mp h
  simp only [lift] at hi
  cases Result.ok_injective hi
  have castv : (UScalar.cast .Usize L).val = L.val := by
    rw [UScalar.cast_val_eq]; apply Nat.mod_eq_of_lt; scalar_tac
  try dsimp only at h
  split at h
  · rename_i lt
    rw [slice_lt, castv] at lt
    obtain ⟨i2, hi2, h⟩ := (bind_eq_ok _ _ _).mp h
    simp only [lift] at hi2
    cases Result.ok_injective hi2
    obtain ⟨b, hb, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨_, hbv⟩ := BeamcProofs.Lift.AtomTable.slice_index_ok hb
    refine ⟨lt, ?_⟩
    have := Result.ok_injective h
    simp only [decide_eq_true_eq] at this
    simp only [castv] at hbv
    rw [← hbv]
    cases b <;> simp_all
  · cases Result.ok_injective h

/-- `labels_not_try` answering `true` on an instruction other than `try` / `jump`: every label it
names, at top level or in a list, passes `label_not_landing`. -/
private theorem labels_not_try_true {landing : Slice Bool} {ins : beamc_core.beam.BeamInstr}
    (h : BeamcCore.Lift.ssa.program.labels_not_try landing ins = ok true)
    (notTry : ins.opcode ≠ beamc_core.beam.opcodes.OP_TRY) (notJump : ins.opcode ≠ beamc_core.beam.opcodes.OP_JUMP) :
    ∀ L : U32, (.Label L ∈ ins.args.val ∨ ∃ items, .List items ∈ ins.args.val ∧ .Label L ∈ items.val) →
      BeamcCore.Lift.ssa.program.label_not_landing landing (.Label L) = ok true := by
  unfold BeamcCore.Lift.ssa.program.labels_not_try at h
  rw [if_pos (by simpa using notTry), if_pos (by simpa using notJump)] at h
  unfold BeamcCore.Lift.ssa.program.labels_not_try_loop0 at h
  -- the inner list loop
  have inner : ∀ (items : alloc.vec.Vec beamc_core.beam.BeamArg) ok0 r,
      BeamcCore.Lift.ssa.program.labels_not_try_loop0_loop0 landing ok0 items 0#usize = ok r → r = true →
      ok0 = true ∧ ∀ b ∈ items.val, BeamcCore.Lift.ssa.program.label_not_landing landing b = ok true := by
    intro items ok0 r hr hrt
    subst hrt
    unfold BeamcCore.Lift.ssa.program.labels_not_try_loop0_loop0 at hr
    refine loop_ind _ (fun (z : Bool × Usize) => items.val.length - z.2.val)
      (fun z => z.1 = true → ok0 = true ∧ ∀ j (hz : j < z.2.val) (hl : j < items.val.length),
        BeamcCore.Lift.ssa.program.label_not_landing landing (items.val[j]'hl) = ok true)
      (fun y => y = true → ok0 = true ∧ ∀ b ∈ items.val,
        BeamcCore.Lift.ssa.program.label_not_landing landing b = ok true) ?_
      (ok0, 0#usize) true (fun h0 => ⟨h0, fun j hz => absurd hz (by simp)⟩) hr rfl
    rintro ⟨okc, k⟩ hinv
    dsimp only at hinv
    dsimp only
    simp only [BeamcCore.Lift.ssa.program.labels_not_try_loop0_loop0.body]
    constructor
    · intro y hy hyt
      split at hy
      · obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
        obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
        obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
        cases Result.ok_injective hy
      · rename_i hge
        rw [vec_lt] at hge
        have hy' := Result.ok_injective hy
        simp only [done.injEq] at hy'
        subst hy'
        obtain ⟨h0, all⟩ := hinv hyt
        refine ⟨h0, fun b hb => ?_⟩
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hb
        exact all j (by omega) hj
    · intro x' hx
      split at hx
      · rename_i hlt
        rw [vec_lt] at hlt
        obtain ⟨ba, hba, hx⟩ := (bind_eq_ok _ _ _).mp hx
        obtain ⟨b, hb, hx⟩ := (bind_eq_ok _ _ _).mp hx
        obtain ⟨k1, hk1, hx⟩ := (bind_eq_ok _ _ _).mp hx
        have hk1v := add1_ok _ _ hk1
        have hx' := Result.ok_injective hx
        simp only [cont.injEq] at hx'
        subst hx'
        refine ⟨fun hok => ?_, by dsimp only; omega⟩
        dsimp only at hok
        simp only [Bool.and_eq_true] at hok
        obtain ⟨h0, all⟩ := hinv hok.1
        obtain ⟨_, hbav⟩ := vec_index_ok hba
        refine ⟨h0, fun j hz hl => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp (hk1v ▸ hz) with hz | rfl
        · exact all j hz hl
        · rw [← hbav, ← hok.2]; exact hb
      · cases Result.ok_injective hx
  have outer := loop_ind _ (fun (z : Bool × Usize) => ins.args.val.length - z.2.val)
    (fun z => z.1 = true → ∀ j (hz : j < z.2.val) (hl : j < ins.args.val.length),
      (∀ items, ins.args.val[j]'hl = .List items → ∀ b ∈ items.val,
        BeamcCore.Lift.ssa.program.label_not_landing landing b = ok true) ∧
      ((∀ items, ins.args.val[j]'hl ≠ .List items) →
        BeamcCore.Lift.ssa.program.label_not_landing landing (ins.args.val[j]'hl) = ok true))
    (fun y => y = true → ∀ j (hl : j < ins.args.val.length),
      (∀ items, ins.args.val[j]'hl = .List items → ∀ b ∈ items.val,
        BeamcCore.Lift.ssa.program.label_not_landing landing b = ok true) ∧
      ((∀ items, ins.args.val[j]'hl ≠ .List items) →
        BeamcCore.Lift.ssa.program.label_not_landing landing (ins.args.val[j]'hl) = ok true)) ?_
    (true, 0#usize) true (fun _ j hz => absurd hz (by simp)) h rfl
  · intro L hL
    rcases hL with top | ⟨items, hitems, mem⟩
    · obtain ⟨j, hj, e⟩ := List.getElem_of_mem top
      have := (outer j hj).2 (fun items e' => by rw [e] at e'; cases e')
      rw [e] at this; exact this
    · obtain ⟨j, hj, e⟩ := List.getElem_of_mem hitems
      exact (outer j hj).1 items e _ mem
  rintro ⟨okc, k⟩ hinv
  dsimp only at hinv
  dsimp only
  simp only [BeamcCore.Lift.ssa.program.labels_not_try_loop0.body]
  constructor
  · intro y hy hyt
    split at hy
    · obtain ⟨ba, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
      cases ba <;> (try dsimp only at hy) <;>
        (obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy; obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy;
         cases Result.ok_injective hy)
    · rename_i hge
      rw [vec_lt] at hge
      have hy' := Result.ok_injective hy
      simp only [done.injEq] at hy'
      subst hy'
      intro j hl
      exact hinv hyt j (by omega) hl
  · intro x' hx
    split at hx
    · rename_i hlt
      rw [vec_lt] at hlt
      obtain ⟨ba, hba, hx⟩ := (bind_eq_ok _ _ _).mp hx
      obtain ⟨_, hbav⟩ := vec_index_ok hba
      generalize hb' : ba = bb at hx
      have cases_ok : ∃ okn : Bool, ∃ k1 : Usize, x' = (okn, k1) ∧ k1.val = k.val + 1 ∧
          (okn = true → okc = true ∧
            (∀ items, bb = .List items → ∀ b ∈ items.val,
              BeamcCore.Lift.ssa.program.label_not_landing landing b = ok true) ∧
            ((∀ items, bb ≠ .List items) →
              BeamcCore.Lift.ssa.program.label_not_landing landing bb = ok true)) := by
        cases bb
        case List items =>
          dsimp only at hx
          obtain ⟨ok2, hok2, hx⟩ := (bind_eq_ok _ _ _).mp hx
          obtain ⟨k1, hk1, hx⟩ := (bind_eq_ok _ _ _).mp hx
          have hx' := Result.ok_injective hx
          simp only [cont.injEq] at hx'
          refine ⟨ok2, k1, hx'.symm, add1_ok _ _ hk1, fun hok => ?_⟩
          obtain ⟨h0, all⟩ := inner items okc ok2 hok2 hok
          refine ⟨h0, fun items' e => ?_, fun ne => absurd rfl (ne items)⟩
          cases e; exact all
        all_goals
          try dsimp only at hx
          obtain ⟨b, hb, hx⟩ := (bind_eq_ok _ _ _).mp hx
          obtain ⟨k1, hk1, hx⟩ := (bind_eq_ok _ _ _).mp hx
          have hx' := Result.ok_injective hx
          simp only [cont.injEq] at hx'
          refine ⟨_, k1, hx'.symm, add1_ok _ _ hk1, fun hok => ?_⟩
          simp only [Bool.and_eq_true] at hok
          refine ⟨hok.1, fun items e => (by cases e), fun _ => ?_⟩
          rw [← hok.2]; exact hb
      obtain ⟨okn, k1, rfl, hk1v, flags⟩ := cases_ok
      refine ⟨fun hok j hz hl => ?_, by dsimp only; omega⟩
      dsimp only at hok hz
      obtain ⟨h0, lst, top⟩ := flags hok
      rcases Nat.lt_succ_iff_lt_or_eq.mp (hk1v ▸ hz) with hz | rfl
      · exact hinv h0 j hz hl
      · rw [← hbav, hb']; exact ⟨lst, top⟩
    · cases Result.ok_injective hx

private theorem sub1 {k k1 : Usize} (run : k - 1#usize = ok k1) : k.val = k1.val + 1 := by
  have spec := UScalar.sub_equiv k 1#usize
  rw [run] at spec
  simp at spec
  simpa using spec.2.1

/-- `try_case_at_landing` answering `true` at a `try_case`: a `label` precedes it past source
markers. -/
private theorem try_case_at_landing_true {code : Slice beamc_core.beam.BeamInstr} {jU : Usize}
    {tc : beamc_core.beam.BeamInstr}
    (h : BeamcCore.Lift.ssa.program.try_case_at_landing code jU = ok true)
    (atJ : code.val[jU.val]? = some tc) (op : tc.opcode = beamc_core.beam.opcodes.OP_TRY_CASE) :
    ∃ k lab, k < jU.val ∧ code.val[k]? = some lab ∧ lab.opcode = beamc_core.beam.opcodes.OP_LABEL ∧
      ∀ i (hi : i < code.val.length), k < i → i < jU.val → SourceMarker (code.val[i]'hi).opcode := by
  have idx : Slice.index_usize code jU = ok tc := by
    unfold Slice.index_usize
    have : code[jU]? = code.val[jU.val]? := rfl
    rw [this, atJ]
  unfold BeamcCore.Lift.ssa.program.try_case_at_landing at h
  have ne : (tc.opcode != beamc_core.beam.opcodes.OP_TRY_CASE) = false := by simp [op]
  simp only [idx, bind_ok, ne, Bool.false_eq_true, ↓reduceIte] at h
  unfold BeamcCore.Lift.ssa.program.try_case_at_landing_loop at h
  refine loop_ind _ (fun (z : Usize × Bool × Bool) => z.1.val)
    (fun z => z.1.val ≤ jU.val ∧
      (z.2.2 = true → z.2.1 = false ∧ ∀ i (hi : i < code.val.length), z.1.val ≤ i → i < jU.val →
        SourceMarker (code.val[i]'hi).opcode) ∧
      (z.2.1 = true → ∃ hk : z.1.val < code.val.length,
        (code.val[z.1.val]'hk).opcode = beamc_core.beam.opcodes.OP_LABEL ∧ z.1.val < jU.val ∧
        ∀ i (hi : i < code.val.length), z.1.val < i → i < jU.val → SourceMarker (code.val[i]'hi).opcode))
    (fun y => y = true → ∃ k lab, k < jU.val ∧ code.val[k]? = some lab ∧
      lab.opcode = beamc_core.beam.opcodes.OP_LABEL ∧
      ∀ i (hi : i < code.val.length), k < i → i < jU.val → SourceMarker (code.val[i]'hi).opcode) ?_
    (jU, false, true) true
    ⟨le_refl _, fun _ => ⟨rfl, fun i _ l1 l2 => absurd l2 (by dsimp only at l1; omega)⟩, fun e => by simp at e⟩ h rfl
  rintro ⟨k, found, scanning⟩ ⟨kle, hscan, hfound⟩
  dsimp only at kle hscan hfound
  simp only [BeamcCore.Lift.ssa.program.try_case_at_landing_loop.body]
  constructor
  · intro y hy hyt
    have yf : y = found := by
      split at hy
      · split at hy
        · obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
          obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
          split at hy
          · cases Result.ok_injective hy
          · obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
            split at hy <;> cases Result.ok_injective hy
        · have hy' := Result.ok_injective hy
          simp only [done.injEq] at hy'
          exact hy'.symm
      · have hy' := Result.ok_injective hy
        simp only [done.injEq] at hy'
        exact hy'.symm
    subst yf
    obtain ⟨hk, lab, klt, mk⟩ := hfound hyt
    exact ⟨k.val, _, klt, List.getElem?_eq_getElem hk, lab, mk⟩
  · intro x' hx
    split at hx
    · rename_i sc
      obtain ⟨ff, marks⟩ := hscan sc
      split at hx
      · obtain ⟨k1, hk1, hx⟩ := (bind_eq_ok _ _ _).mp hx
        have k1v := sub1 hk1
        obtain ⟨bi, hbi, hx⟩ := (bind_eq_ok _ _ _).mp hx
        obtain ⟨hk1l, hbiv⟩ := BeamcProofs.Lift.AtomTable.slice_index_ok hbi
        split at hx
        · rename_i isLab
          have hx' := Result.ok_injective hx
          simp only [cont.injEq] at hx'
          subst hx'
          dsimp only
          refine ⟨⟨by omega, fun e => by simp at e, fun _ => ⟨hk1l, ?_, by omega,
            fun i hi l1 l2 => marks i hi (by omega) l2⟩⟩, by omega⟩
          rw [← hbiv]; exact isLab
        · obtain ⟨b, hb, hx⟩ := (bind_eq_ok _ _ _).mp hx
          rw [source_marker_eq] at hb
          split at hx
          · rename_i bt
            have hx' := Result.ok_injective hx
            simp only [cont.injEq] at hx'
            subst hx'
            dsimp only
            have mk : SourceMarker bi.opcode := by
              cases Result.ok_injective hb
              simpa using bt
            refine ⟨⟨by omega, fun _ => ⟨ff, fun i hi l1 l2 => ?_⟩, fun e => by simp [ff] at e⟩, by omega⟩
            rcases Nat.eq_or_lt_of_le l1 with e | lt
            · subst e
              rw [← hbiv]
              exact mk
            · exact marks i hi (by omega) l2
          · have hx' := Result.ok_injective hx
            simp only [cont.injEq] at hx'
            subst hx'
            dsimp only
            exact ⟨⟨by omega, fun e => by simp at e, fun e => by simp [ff] at e⟩, by omega⟩
      · cases Result.ok_injective hx
    · cases Result.ok_injective hx

/-- `module_labels_not_try` answering `true`. -/
private theorem module_labels_not_try_true {m : beamc_core.beam.BeamModule}
    (h : BeamcCore.Lift.ssa.program.module_labels_not_try m = ok true) :
    ∃ landing, BeamcCore.Lift.ssa.program.try_landings m = ok landing ∧
      (∀ ins ∈ m.code.val, BeamcCore.Lift.ssa.program.labels_not_try (alloc.vec.Vec.deref landing) ins = ok true) ∧
      (∀ ins ∈ m.code.val, BeamcCore.Lift.ssa.program.try_label_case (alloc.vec.Vec.deref landing) ins = ok true) ∧
      ∀ jU : Usize, jU.val < m.code.val.length →
        BeamcCore.Lift.ssa.program.try_case_at_landing (alloc.vec.Vec.deref m.code) jU = ok true := by
  unfold BeamcCore.Lift.ssa.program.module_labels_not_try at h
  obtain ⟨landing, hl, h⟩ := (bind_eq_ok _ _ _).mp h
  refine ⟨landing, hl, ?_⟩
  unfold BeamcCore.Lift.ssa.program.module_labels_not_try_loop at h
  refine loop_ind _ (fun (z : Bool × Usize) => m.code.val.length - z.2.val)
    (fun z => z.1 = true → (∀ j (hz : j < z.2.val) (hl : j < m.code.val.length),
      BeamcCore.Lift.ssa.program.labels_not_try (alloc.vec.Vec.deref landing) (m.code.val[j]'hl) = ok true ∧
      BeamcCore.Lift.ssa.program.try_label_case (alloc.vec.Vec.deref landing) (m.code.val[j]'hl) = ok true) ∧
      ∀ jU : Usize, jU.val < z.2.val →
        BeamcCore.Lift.ssa.program.try_case_at_landing (alloc.vec.Vec.deref m.code) jU = ok true)
    (fun y => y = true → (∀ ins ∈ m.code.val,
      BeamcCore.Lift.ssa.program.labels_not_try (alloc.vec.Vec.deref landing) ins = ok true) ∧
      (∀ ins ∈ m.code.val,
      BeamcCore.Lift.ssa.program.try_label_case (alloc.vec.Vec.deref landing) ins = ok true) ∧
      ∀ jU : Usize, jU.val < m.code.val.length →
        BeamcCore.Lift.ssa.program.try_case_at_landing (alloc.vec.Vec.deref m.code) jU = ok true) ?_
    (true, 0#usize) true (fun _ => ⟨fun j hz => absurd hz (by simp), fun jU hz => absurd hz (by simp)⟩) h rfl
  rintro ⟨okc, k⟩ hinv
  dsimp only at hinv
  dsimp only
  simp only [BeamcCore.Lift.ssa.program.module_labels_not_try_loop.body]
  constructor
  · intro y hy hyt
    split at hy
    · obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
      obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
      obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
      obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
      obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
      cases Result.ok_injective hy
    · rename_i hge
      rw [vec_lt] at hge
      have hy' := Result.ok_injective hy
      simp only [done.injEq] at hy'
      subst hy'
      obtain ⟨labs, cases⟩ := hinv hyt
      refine ⟨fun ins hins => ?_, fun ins hins => ?_, fun jU hj => cases jU (by omega)⟩
      · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hins
        exact (labs j (by omega) hj).1
      · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hins
        exact (labs j (by omega) hj).2
  · intro x' hx
    split at hx
    · rename_i hlt
      rw [vec_lt] at hlt
      obtain ⟨bi, hbi, hx⟩ := (bind_eq_ok _ _ _).mp hx
      obtain ⟨b, hb, hx⟩ := (bind_eq_ok _ _ _).mp hx
      obtain ⟨b1, hb1, hx⟩ := (bind_eq_ok _ _ _).mp hx
      obtain ⟨b2, hb2, hx⟩ := (bind_eq_ok _ _ _).mp hx
      obtain ⟨k1, hk1, hx⟩ := (bind_eq_ok _ _ _).mp hx
      have hk1v := add1_ok _ _ hk1
      have hx' := Result.ok_injective hx
      simp only [cont.injEq] at hx'
      subst hx'
      refine ⟨fun hok => ?_, by dsimp only; omega⟩
      dsimp only at hok
      simp only [Bool.and_eq_true] at hok
      obtain ⟨labs, cases⟩ := hinv hok.1.1.1
      obtain ⟨_, hbiv⟩ := vec_index_ok hbi
      refine ⟨fun j hz hl => ?_, fun jU hz => ?_⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.mp (hk1v ▸ hz) with hz | rfl
        · exact labs j hz hl
        · rw [← hbiv]
          rw [hok.1.1.2] at hb
          rw [hok.1.2] at hb1
          exact ⟨hb, hb1⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.mp (hk1v ▸ hz) with hz | e
        · exact cases jU hz
        · have : jU = k := UScalar.eq_of_val_eq e
          subst this
          rw [hok.2] at hb2
          exact hb2
    · cases Result.ok_injective hx

/-! ### `TRY-LABEL-CASE` -/

/-- **`TRY-LABEL-CASE`**: every label a `try` names opens a try landing. -/
def TryLabelCase (beam : BeamcCore.Lift.beam.BeamProgram) : Prop :=
  ∀ m ∈ beam.modules.val, ∀ ins ∈ m.code.val, ins.opcode = beamc_core.beam.opcodes.OP_TRY →
    ∀ L : U32, .Label L ∈ ins.args.val → TryLanding m L.val

/-- `label_number` naming a label: a `label` instruction with that one unsigned operand. -/
private theorem label_number_some {lab : beamc_core.beam.BeamInstr} {w : U64}
    (h : BeamcCore.Lift.ssa.program.label_number lab = ok (some w)) :
    lab.opcode = beamc_core.beam.opcodes.OP_LABEL ∧ lab.args.val = [.Unsigned w] := by
  unfold BeamcCore.Lift.ssa.program.label_number at h
  split at h
  · rename_i op
    try dsimp only at h
    split at h
    · rename_i len1
      obtain ⟨ba, hba, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨hlt, hbav⟩ := vec_index_ok hba
      have l1 : lab.args.val.length = 1 := by
        have := congrArg UScalar.val len1
        simpa [alloc.vec.Vec.len] using this
      cases ba
      case Unsigned l =>
        simp only [ok.injEq, Option.some.injEq] at h
        subst h
        refine ⟨op, ?_⟩
        have h0 : lab.args.val[0]? = some (.Unsigned l) := by
          have := List.getElem?_eq_getElem hlt
          rw [← hbav] at this
          exact this
        cases hl : lab.args.val with
        | nil => simp [hl] at l1
        | cons x xs =>
          cases xs with
          | nil =>
            rw [hl] at h0
            simp at h0
            rw [h0]
          | cons y ys => simp [hl] at l1
      all_goals simp at h
    · cases Result.ok_injective h
  · cases Result.ok_injective h

/-- The skip loop of `opens_try_landing` passes over source markers only. -/
private theorem skip_sound {code : Slice beamc_core.beam.BeamInstr} (z r : Usize)
    (h : BeamcCore.Lift.ssa.program.opens_try_landing_loop code z = ok r) :
    z.val ≤ r.val ∧ ∀ i (hi : i < code.val.length), z.val ≤ i → i < r.val →
      SourceMarker (code.val[i]'hi).opcode := by
  unfold BeamcCore.Lift.ssa.program.opens_try_landing_loop at h
  refine loop_ind _ (fun j : Usize => code.val.length - j.val)
    (fun j => z.val ≤ j.val ∧ ∀ i (hi : i < code.val.length), z.val ≤ i → i < j.val →
      SourceMarker (code.val[i]'hi).opcode)
    (fun r => z.val ≤ r.val ∧ ∀ i (hi : i < code.val.length), z.val ≤ i → i < r.val →
      SourceMarker (code.val[i]'hi).opcode) ?_ z r ⟨le_refl _, fun i _ l1 l2 => absurd l2 (by omega)⟩ h
  rintro j ⟨zj, marks⟩
  simp only [BeamcCore.Lift.ssa.program.opens_try_landing_loop.body]
  constructor
  · intro y hy
    split at hy
    · obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
      obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
      split at hy
      · obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
        cases Result.ok_injective hy
      · have hy' := Result.ok_injective hy
        simp only [done.injEq] at hy'
        subst hy'
        exact ⟨zj, marks⟩
    · have hy' := Result.ok_injective hy
      simp only [done.injEq] at hy'
      subst hy'
      exact ⟨zj, marks⟩
  · intro x' hx
    split at hx
    · obtain ⟨bi, hbi, hx⟩ := (bind_eq_ok _ _ _).mp hx
      obtain ⟨hjl, hbiv⟩ := BeamcProofs.Lift.AtomTable.slice_index_ok hbi
      obtain ⟨b, hb, hx⟩ := (bind_eq_ok _ _ _).mp hx
      rw [source_marker_eq] at hb
      split at hx
      · rename_i bt
        obtain ⟨j1, hj1, hx⟩ := (bind_eq_ok _ _ _).mp hx
        have hj1v := add1_ok _ _ hj1
        have hx' := Result.ok_injective hx
        simp only [cont.injEq] at hx'
        subst hx'
        have mk : SourceMarker bi.opcode := by
          cases Result.ok_injective hb
          simpa using bt
        refine ⟨⟨by omega, fun i hi l1 l2 => ?_⟩, by omega⟩
        rcases Nat.lt_or_ge i j.val with lt | ge
        · exact marks i hi l1 lt
        · have e : i = j.val := by omega
          subst e
          rw [← hbiv]
          exact mk
      · cases Result.ok_injective hx
    · cases Result.ok_injective hx

/-- `opens_try_landing` answering `true`: past source markers after the label, `try_case`. -/
private theorem opens_sound {code : Slice beamc_core.beam.BeamInstr} {kU : Usize}
    (h : BeamcCore.Lift.ssa.program.opens_try_landing code kU = ok true) :
    ∃ (j : Nat) (tc : beamc_core.beam.BeamInstr), kU.val < j ∧
      (∀ i (hi : i < code.val.length), kU.val < i → i < j → SourceMarker (code.val[i]'hi).opcode) ∧
      code.val[j]? = some tc ∧ tc.opcode = beamc_core.beam.opcodes.OP_TRY_CASE := by
  unfold BeamcCore.Lift.ssa.program.opens_try_landing at h
  obtain ⟨k1, hk1, h⟩ := (bind_eq_ok _ _ _).mp h
  have hk1v := add1_ok _ _ hk1
  obtain ⟨j1, hj1, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨le, marks⟩ := skip_sound k1 j1 hj1
  try dsimp only at h
  split at h
  · obtain ⟨bi, hbi, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨hjl, hbiv⟩ := BeamcProofs.Lift.AtomTable.slice_index_ok hbi
    have e := Result.ok_injective h
    simp only [decide_eq_true_eq] at e
    refine ⟨j1.val, bi, by omega, fun i hi l1 l2 => marks i hi (by omega) l2, ?_, e⟩
    rw [hbiv]
    exact List.getElem?_eq_getElem hjl
  · cases Result.ok_injective h

private theorem resize_false {n : Usize} {v : alloc.vec.Vec Bool}
    (ran : alloc.vec.Vec.resize core.clone.CloneBool (alloc.vec.Vec.new Bool) n false = ok v) :
    ∀ (i : Nat) (hi : i < v.val.length), v.val[i]'hi = false := by
  have spec := alloc.vec.Vec.resize_spec core.clone.CloneBool (alloc.vec.Vec.new Bool) n false rfl
  rw [ran] at spec
  have content : v.val = List.replicate n.val false := by
    simpa [List.resize] using (WP.spec_ok v).mp spec
  intro i hi
  have hi' : i < n.val := by simpa [content] using hi
  have e : v.val[i]? = some false := by simp [content, hi']
  rw [List.getElem?_eq_getElem hi] at e
  exact Option.some.inj e

/-- Every label `try_landings` marks has a `label` instruction opening a try landing. -/
private theorem try_landings_sound {m : beamc_core.beam.BeamModule} {landing : alloc.vec.Vec Bool}
    (h : BeamcCore.Lift.ssa.program.try_landings m = ok landing) :
    ∀ (l : Nat) (hl : l < landing.val.length), landing.val[l]'hl = true →
      ∃ (k : Nat) (hk : k < m.code.val.length) (kU : Usize) (w : U64), kU.val = k ∧
        BeamcCore.Lift.ssa.program.label_number (m.code.val[k]'hk) = ok (some w) ∧ w.val = l ∧
        BeamcCore.Lift.ssa.program.opens_try_landing (alloc.vec.Vec.deref m.code) kU = ok true := by
  unfold BeamcCore.Lift.ssa.program.try_landings at h
  obtain ⟨⟨v, top⟩, h0, h⟩ := (bind_eq_ok _ _ _).mp h
  try dsimp only at h
  have hv : v = m.code := by
    unfold BeamcCore.Lift.ssa.program.try_landings_loop0 at h0
    have := loop_ind _ (fun (z : U64 × Usize) => m.code.val.length - z.2.val) (fun _ => True)
      (fun (y : alloc.vec.Vec beamc_core.beam.BeamInstr × U64) => y.1 = m.code) ?_ (0#u64, 0#usize) (v, top)
      trivial h0
    · exact this
    rintro ⟨t, i⟩ _
    simp only [BeamcCore.Lift.ssa.program.try_landings_loop0.body]
    constructor
    · intro y hy
      split at hy
      · obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
        obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
        obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
        obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
        cases Result.ok_injective hy
      · have hy' := Result.ok_injective hy
        simp only [done.injEq] at hy'
        subst hy'; rfl
    · intro x' hx
      split at hx
      · rename_i hlt
        rw [vec_lt] at hlt
        obtain ⟨_, -, hx⟩ := (bind_eq_ok _ _ _).mp hx
        obtain ⟨_, -, hx⟩ := (bind_eq_ok _ _ _).mp hx
        obtain ⟨_, -, hx⟩ := (bind_eq_ok _ _ _).mp hx
        obtain ⟨i2, hi2, hx⟩ := (bind_eq_ok _ _ _).mp hx
        have iv := add1_ok _ _ hi2
        have hx' := Result.ok_injective hx
        simp only [cont.injEq] at hx'
        subst hx'
        exact ⟨trivial, by dsimp only; omega⟩
      · cases Result.ok_injective hx
  subst hv
  obtain ⟨start, hstart, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨landing0, h1, h⟩ := (bind_eq_ok _ _ _).mp h
  have zero : ∀ (i : Nat) (hi : i < landing0.val.length), landing0.val[i]'hi = false := by
    split at h1
    · obtain ⟨n, -, h1⟩ := (bind_eq_ok _ _ _).mp h1
      exact resize_false h1
    · cases Result.ok_injective h1
      intro i hi
      simp [alloc.vec.Vec.new] at hi
  unfold BeamcCore.Lift.ssa.program.try_landings_loop1 at h
  refine loop_ind _ (fun (z : alloc.vec.Vec Bool × Usize) => m.code.val.length - z.2.val)
    (fun z => ∀ (l : Nat) (hl : l < z.1.val.length), z.1.val[l]'hl = true →
      ∃ (k : Nat) (hk : k < m.code.val.length) (kU : Usize) (w : U64), kU.val = k ∧
        BeamcCore.Lift.ssa.program.label_number (m.code.val[k]'hk) = ok (some w) ∧ w.val = l ∧
        BeamcCore.Lift.ssa.program.opens_try_landing (alloc.vec.Vec.deref m.code) kU = ok true)
    (fun (y : alloc.vec.Vec Bool) => ∀ (l : Nat) (hl : l < y.val.length), y.val[l]'hl = true →
      ∃ (k : Nat) (hk : k < m.code.val.length) (kU : Usize) (w : U64), kU.val = k ∧
        BeamcCore.Lift.ssa.program.label_number (m.code.val[k]'hk) = ok (some w) ∧ w.val = l ∧
        BeamcCore.Lift.ssa.program.opens_try_landing (alloc.vec.Vec.deref m.code) kU = ok true) ?_
    (landing0, 0#usize) landing (fun l hl e => by
      try dsimp only at hl e
      rw [zero l hl] at e; cases e) h
  rintro ⟨cur, k⟩ hinv
  dsimp only at hinv
  simp only [BeamcCore.Lift.ssa.program.try_landings_loop1.body]
  constructor
  · intro y hy
    split at hy
    · obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
      obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
      obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
      obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
      cases Result.ok_injective hy
    · have hy' := Result.ok_injective hy
      simp only [done.injEq] at hy'
      subst hy'
      exact hinv
  · intro x' hx
    split at hx
    · rename_i hlt
      rw [vec_lt] at hlt
      obtain ⟨bi, hbi, hx⟩ := (bind_eq_ok _ _ _).mp hx
      obtain ⟨_, hbiv⟩ := vec_index_ok hbi
      obtain ⟨o, ho, hx⟩ := (bind_eq_ok _ _ _).mp hx
      obtain ⟨cur1, hcur1, hx⟩ := (bind_eq_ok _ _ _).mp hx
      obtain ⟨k1, hk1, hx⟩ := (bind_eq_ok _ _ _).mp hx
      have hk1v := add1_ok _ _ hk1
      have hx' := Result.ok_injective hx
      simp only [cont.injEq] at hx'
      subst hx'
      refine ⟨?_, by dsimp only; omega⟩
      dsimp only
      cases o with
      | none =>
        cases Result.ok_injective hcur1
        exact hinv
      | some l0 =>
        obtain ⟨i2, hi2, hcur1⟩ := (bind_eq_ok _ _ _).mp hcur1
        simp only [lift] at hi2
        cases Result.ok_injective hi2
        split at hcur1
        · rename_i lt0
          have lt0v : l0.val < cur.val.length := by
            have : l0.val < (UScalar.cast .U64 (alloc.vec.Vec.len cur)).val := lt0
            rwa [cast_len_val] at this
          obtain ⟨b, hb, hcur1⟩ := (bind_eq_ok _ _ _).mp hcur1
          cases b
          · simp only [Bool.false_eq_true, ↓reduceIte] at hcur1
            cases Result.ok_injective hcur1
            exact hinv
          · simp only [↓reduceIte] at hcur1
            obtain ⟨i3, hi3, hcur1⟩ := (bind_eq_ok _ _ _).mp hcur1
            simp only [lift] at hi3
            cases Result.ok_injective hi3
            obtain ⟨⟨_, back⟩, hmut, hcur1⟩ := (bind_eq_ok _ _ _).mp hcur1
            try dsimp only at hcur1
            cases Result.ok_injective hcur1
            obtain ⟨_, hset⟩ := BeamcProofs.Lift.AtomTable.vec_index_mut_ok hmut
            have castv : (UScalar.cast .Usize l0).val = l0.val := by
              rw [UScalar.cast_val_eq]; apply Nat.mod_eq_of_lt
              have := cur.property; scalar_tac
            have hs := hset true
            simp only at hs
            rw [castv] at hs
            have lenEq : (back true).val.length = cur.val.length := by rw [hs]; simp
            intro n hn hnt
            by_cases e : n = l0.val
            · subst e
              refine ⟨k.val, hlt, k, l0, rfl, ?_, rfl, hb⟩
              rw [← hbiv]
              exact ho
            · have hn' : n < cur.val.length := by omega
              apply hinv n hn'
              have same : (back true).val[n]'hn = cur.val[n]'hn' := by
                simp only [hs, List.getElem_set]
                simp [show l0.val ≠ n from fun h => e h.symm]
              rwa [same] at hnt
        · cases Result.ok_injective hcur1
          exact hinv
    · cases Result.ok_injective hx

/-- `try_label_case` answering `true` on a `try`: every label it names is marked. -/
private theorem try_label_case_true {landing : Slice Bool} {ins : beamc_core.beam.BeamInstr}
    (h : BeamcCore.Lift.ssa.program.try_label_case landing ins = ok true)
    (op : ins.opcode = beamc_core.beam.opcodes.OP_TRY) :
    ∀ L : U32, .Label L ∈ ins.args.val → ∃ hl : L.val < landing.val.length, landing.val[L.val]'hl = true := by
  unfold BeamcCore.Lift.ssa.program.try_label_case at h
  rw [if_pos op] at h
  unfold BeamcCore.Lift.ssa.program.try_label_case_loop at h
  have key := loop_ind _ (fun (z : Bool × Usize) => ins.args.val.length - z.2.val)
    (fun z => z.1 = true → ∀ j (hz : j < z.2.val) (hl : j < ins.args.val.length) (L : U32),
      ins.args.val[j]'hl = .Label L → ∃ hL : L.val < landing.val.length, landing.val[L.val]'hL = true)
    (fun y => y = true → ∀ j (hl : j < ins.args.val.length) (L : U32),
      ins.args.val[j]'hl = .Label L → ∃ hL : L.val < landing.val.length, landing.val[L.val]'hL = true) ?_
    (true, 0#usize) true (fun _ j hz => absurd hz (by simp)) h rfl
  · intro L mem
    obtain ⟨j, hj, e⟩ := List.getElem_of_mem mem
    exact key j hj L e
  rintro ⟨okc, k⟩ hinv
  dsimp only at hinv
  dsimp only
  simp only [BeamcCore.Lift.ssa.program.try_label_case_loop.body]
  constructor
  · intro y hy hyt
    split at hy
    · obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
      obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
      obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
      cases Result.ok_injective hy
    · rename_i hge
      rw [vec_lt] at hge
      have hy' := Result.ok_injective hy
      simp only [done.injEq] at hy'
      subst hy'
      intro j hl L e
      exact hinv hyt j (by omega) hl L e
  · intro x' hx
    split at hx
    · rename_i hlt
      rw [vec_lt] at hlt
      obtain ⟨ba, hba, hx⟩ := (bind_eq_ok _ _ _).mp hx
      obtain ⟨_, hbav⟩ := vec_index_ok hba
      obtain ⟨ok2, hok2, hx⟩ := (bind_eq_ok _ _ _).mp hx
      obtain ⟨k1, hk1, hx⟩ := (bind_eq_ok _ _ _).mp hx
      have hk1v := add1_ok _ _ hk1
      have hx' := Result.ok_injective hx
      simp only [cont.injEq] at hx'
      subst hx'
      have step : ok2 = true → okc = true ∧ ∀ L : U32, ba = .Label L →
          ∃ hL : L.val < landing.val.length, landing.val[L.val]'hL = true := by
        intro h2
        cases ba
        case Label l =>
          dsimp only at hok2
          obtain ⟨i1, hi1, hok2⟩ := (bind_eq_ok _ _ _).mp hok2
          simp only [lift] at hi1
          cases Result.ok_injective hi1
          obtain ⟨b, hb, hok2⟩ := (bind_eq_ok _ _ _).mp hok2
          have e := Result.ok_injective hok2
          rw [← e] at h2
          simp only [Bool.and_eq_true] at h2
          refine ⟨h2.1, fun L eL => ?_⟩
          cases eL
          have castv : (UScalar.cast .Usize l).val = l.val := by
            rw [UScalar.cast_val_eq]; apply Nat.mod_eq_of_lt; scalar_tac
          try dsimp only at hb
          split at hb
          · rename_i lt
            rw [slice_lt, castv] at lt
            obtain ⟨i3, hi3, hb⟩ := (bind_eq_ok _ _ _).mp hb
            simp only [lift] at hi3
            cases Result.ok_injective hi3
            obtain ⟨_, hbv⟩ := BeamcProofs.Lift.AtomTable.slice_index_ok hb
            simp only [castv] at hbv
            refine ⟨lt, ?_⟩
            rw [← hbv]
            exact h2.2
          · cases Result.ok_injective hb
            simp at h2
        all_goals
          dsimp only at hok2
          have e := Result.ok_injective hok2
          subst e
          exact ⟨h2, fun L e => by cases e⟩
      refine ⟨fun hok j hz hl L e => ?_, by dsimp only; omega⟩
      dsimp only at hok hz
      obtain ⟨h0, lab⟩ := step hok
      rcases Nat.lt_succ_iff_lt_or_eq.mp (hk1v ▸ hz) with hz | rfl
      · exact hinv h0 j hz hl L e
      · rw [← hbav] at e
        exact lab L e
    · cases Result.ok_injective hx

/-- **`TRY-LABEL-CASE` from the certified build** (`check_narrow`, `module_labels_not_try`). -/
theorem tryLabelCase_of_narrow {prog : BeamcCore.Lift.beam.BeamProgram} {core : ssa.SsaProgram}
    (h : BeamcCore.Lift.ssa.program.check_narrow prog core true = ok (.Ok ())) :
    TryLabelCase prog := by
  intro m hm ins hins op L mem
  obtain ⟨landing, hland, -, tryCases, -⟩ := module_labels_not_try_true (modules_labels_of_narrow h m hm).2
  obtain ⟨hl, marked⟩ := try_label_case_true (tryCases ins hins) op L mem
  have hl' : L.val < landing.val.length := by simpa [BeamcProofs.Ssa.deref_val] using hl
  have marked' : landing.val[L.val]'hl' = true := by simpa [BeamcProofs.Ssa.deref_val] using marked
  obtain ⟨k, hk, kU, w, hkU, lab, wL, opens⟩ := try_landings_sound hland L.val hl' marked'
  obtain ⟨labOp, labArgs⟩ := label_number_some lab
  obtain ⟨j, tc, kj, marks, atJ, tcOp⟩ := opens_sound opens
  refine ⟨k, j, _, tc, w, List.getElem?_eq_getElem hk, labOp, labArgs, wL, by omega, ?_, ?_, tcOp⟩
  · intro i hi l1 l2
    have := marks i (by simpa [BeamcProofs.Ssa.deref_val] using hi) (by omega) l2
    simpa [BeamcProofs.Ssa.deref_val] using this
  · simpa [BeamcProofs.Ssa.deref_val] using atJ

/-- **`LABEL-NOT-TRY` from the certified build** (`check_narrow`, `module_labels_not_try`). -/
theorem labelNotTry_of_narrow {prog : BeamcCore.Lift.beam.BeamProgram} {core : ssa.SsaProgram}
    (h : BeamcCore.Lift.ssa.program.check_narrow prog core true = ok (.Ok ())) :
    LabelNotTry prog := by
  intro m hm ins hins notTry notJump L hL landingOf
  obtain ⟨landing, hland, allIns, -, -⟩ := module_labels_not_try_true (modules_labels_of_narrow h m hm).2
  have pass := labels_not_try_true (allIns ins hins) notTry notJump L hL
  obtain ⟨hl, unmarked⟩ := label_not_landing_label pass
  obtain ⟨k, j, lab, tc, w, atK, labOp, labArgs, wL, kj, lines, atJ, tcOp⟩ := landingOf
  have hk : k < m.code.val.length := (List.getElem?_eq_some_iff.mp atK).1
  have labEq : m.code.val[k]'hk = lab := Option.some.inj ((List.getElem?_eq_getElem hk).symm.trans atK)
  obtain ⟨kU, hkU⟩ : ∃ kU : Usize, kU.val = k := ⟨⟨BitVec.ofNat _ k⟩, by
    simp only [UScalar.val]; rw [BitVec.toNat_ofNat]; apply Nat.mod_eq_of_lt
    have := m.code.property; scalar_tac⟩
  have opens := opens_of_landing (code := alloc.vec.Vec.deref m.code) kj
    (by simpa [BeamcProofs.Ssa.deref_val] using lines) (by simpa [BeamcProofs.Ssa.deref_val] using atJ) tcOp kU hkU
  have hw : w.val < landing.val.length := by
    rw [wL]; simpa [BeamcProofs.Ssa.deref_val] using hl
  have marked := try_landings_marks hland k hk kU w hkU (by rw [labEq]; exact label_number_of labOp labArgs) opens hw
  have same : (alloc.vec.Vec.deref landing).val[L.val]'hl = landing.val[w.val]'hw := by
    simp only [BeamcProofs.Ssa.deref_val, wL]
  rw [same, marked] at unmarked
  cases unmarked

/-- **`TRY-CASE-AT-LANDING` from the certified build** (`check_narrow`, `module_labels_not_try`). -/
theorem tryCaseAtLanding_of_narrow {prog : BeamcCore.Lift.beam.BeamProgram} {core : ssa.SsaProgram}
    (h : BeamcCore.Lift.ssa.program.check_narrow prog core true = ok (.Ok ())) :
    TryCaseAtLanding prog := by
  intro m hm j tc atJ op
  obtain ⟨landing, -, -, -, atLanding⟩ := module_labels_not_try_true (modules_labels_of_narrow h m hm).2
  have hj : j < m.code.val.length := (List.getElem?_eq_some_iff.mp atJ).1
  obtain ⟨jU, hjU⟩ : ∃ jU : Usize, jU.val = j := ⟨⟨BitVec.ofNat _ j⟩, by
    simp only [UScalar.val]; rw [BitVec.toNat_ofNat]; apply Nat.mod_eq_of_lt
    have := m.code.property; scalar_tac⟩
  subst hjU
  have r := try_case_at_landing_true (code := alloc.vec.Vec.deref m.code) (atLanding jU hj)
    (by simpa [BeamcProofs.Ssa.deref_val] using atJ) op
  simpa [BeamcProofs.Ssa.deref_val] using r

/-- The literal pool of a program the narrow check accepts passes `pool_node_narrow` node by node. -/
theorem pool_of_narrow {prog : BeamcCore.Lift.beam.BeamProgram} {core : ssa.SsaProgram}
    (h : BeamcCore.Lift.ssa.program.check_narrow prog core true = ok (.Ok ())) :
    ∀ k (hk : k < core.literals.val.length),
      BeamcProofs.Opt.Extracted.CoreToFullSsa.PoolNodeOk core.literals.val[k] k := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, p, hp, pge, -⟩ := Narrow.check_narrow_ok' h
  exact first_wide_pool_node_ok hp pge

/-- **LIT-POOL-NO-APPLY-FUN**: the literal pool of a program the narrow check accepts holds no
export fun `fun erlang:apply/2,3` (APPLY-VIA-CALLFUN-MACH basis (1)). -/
theorem pool_no_apply_of_narrow {prog : BeamcCore.Lift.beam.BeamProgram} {core : ssa.SsaProgram}
    (h : BeamcCore.Lift.ssa.program.check_narrow prog core true = ok (.Ok ())) :
    ∀ k (hk : k < core.literals.val.length), NoApplyFun core core.literals.val[k] := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, p, hp, pge, -⟩ := Narrow.check_narrow_ok' h
  exact fun k hk => (first_wide_pool_node_all (fun node _ => NoApplyFun core node)
    (fun hb => pool_node_narrow_no_apply hb) hp pge k hk).1

/-- **`LiteralsLinked core`** (`LiftHopF0Reference`) from the narrow check: a kept `ConstLiteral`
writes a `Term` value of a pool node, and the whole pool converts. -/
theorem literalsLinked_of_narrow {prog : BeamcCore.Lift.beam.BeamProgram} {core : ssa.SsaProgram}
    (h : BeamcCore.Lift.ssa.program.check_narrow prog core true = ok (.Ok ())) :
    ∀ f ∈ core.functions.val, ∀ b ∈ f.blocks.val, ∀ d id,
      ssa.SsaInstr.ConstLiteral d id ∈ b.instrs.val →
      f.val_types.val[d.val]? = some .Term ∧
        ((BeamcProofs.Opt.Extracted.CoreToFullSsa.programLink (funIndex := none) core).literal id.val).isSome := by
  intro f fMem b bMem d id mem
  have kept := ((Narrow.check_narrow_ok h).2.1 f fMem b bMem).2.1 _ mem
  obtain ⟨ty, lt⟩ := kept_literal kept
  rw [Narrow.deref_val'] at ty
  obtain ⟨v, hv⟩ := BeamcProofs.Opt.Extracted.CoreToFullSsa.literalTable_values (pool_of_narrow h) id.val lt
  exact ⟨ty, by simp [hv]⟩

end BeamcProofs.Top.NarrowLiterals
