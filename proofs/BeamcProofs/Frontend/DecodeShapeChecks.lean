/-
What the operand-shape predicates of `validate::check_loader_shape`
(`crates/beamc-core/src/beam/validate.rs`) guarantee, in the reference front end's terms
(`Frontend.heapNeed`, `Frontend.yRegister`, `Frontend.register`).
-/
import BeamcProofs.Frontend.DecodeShapeOps

namespace BeamcProofs.Frontend

open Aeneas Aeneas.Std Result beamc_core beam

private theorem vec_index_some' {α : Type} {v : alloc.vec.Vec α} {i : Usize} {x : α}
    (h : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i = ok x) :
    v.val[i.val]? = some x := vec_index_some h

private theorem bne_false {x : U16} {n : Nat} (op : x.val = n) (lit : U16) (hl : lit.val = n) :
    (x != lit) = false := by
  simp only [bne_eq_false_iff_eq]
  exact UScalar.eq_of_val_eq (by rw [op, hl])

private theorem add_val' {x y z : U64} (h : x + y = ok z) : z.val = x.val + y.val := by
  have a := UScalar.add_equiv x y
  rw [h] at a
  simpa using a.2.1

private theorem mul_val' {x y z : U64} (h : x * y = ok z) : z.val = x.val * y.val := by
  have a := UScalar.mul_equiv x y
  first
    | (rw [h] at a; simpa using a.2.1)
    | (change UScalar.mul x y = ok z at h; rw [h] at a; simpa using a.2.1)

/-! ### `trim` -/

theorem trim_ok_true {ins : BeamInstr} (h : beam.validate.trim_ok ins = ok true)
    (op : ins.opcode.val = 136) :
    ∀ n r, ins.args.val[0]? = some (.Unsigned n) → ins.args.val[1]? = some (.Unsigned r) →
      n.val + r.val ≤ 1024 := by
  intro n r hn hr
  unfold beam.validate.trim_ok at h
  rw [show beam.opcodes.OP_TRIM = 136#u16 by rw [beam.opcodes.OP_TRIM],
    bne_false op 136#u16 rfl] at h
  simp only [Bool.false_eq_true, ↓reduceIte] at h
  obtain ⟨a0, h0, h⟩ := (bind_tc_ok_iff _ _ _).mp h
  obtain ⟨a1, h1, h⟩ := (bind_tc_ok_iff _ _ _).mp h
  rw [show ins.args.val[0]? = some a0 by simpa using vec_index_some h0] at hn
  rw [show ins.args.val[1]? = some a1 by simpa using vec_index_some h1] at hr
  cases Option.some.inj hn
  cases Option.some.inj hr
  try dsimp only at h
  obtain ⟨i, hi, h⟩ := (bind_tc_ok_iff _ _ _).mp h
  have iv : i.val = 1024 := by
    rw [← Result.ok_injective hi, UScalar.cast_val_mod_pow_of_inBounds_eq _ _
      (by rw [beam.MAX_REG]; decide)]
    rw [beam.MAX_REG]; rfl
  split at h
  · rename_i le
    obtain ⟨i1, hi1, h⟩ := (bind_tc_ok_iff _ _ _).mp h
    have i1v : i1.val = 1024 := by
      rw [← Result.ok_injective hi1, UScalar.cast_val_mod_pow_of_inBounds_eq _ _
        (by rw [beam.MAX_REG]; decide)]
      rw [beam.MAX_REG]; rfl
    obtain ⟨i2, hi2, h⟩ := (bind_tc_ok_iff _ _ _).mp h
    have le' : n.val ≤ i.val := le
    have i2v : i2.val = i1.val - n.val := by
      have a := UScalar.sub_equiv i1 n
      rw [hi2] at a
      simp at a; omega
    have rle : r.val ≤ i2.val := by
      have := Result.ok_injective h
      simpa using this
    omega
  · have := Result.ok_injective h
    simp at this

/-! ### Native records -/

/-- A register operand as `validate::is_reg` accepts it. -/
def IsReg : BeamArg → Prop
  | .XReg _ | .YReg _ | .TypedReg _ _ _ => True
  | _ => False

theorem is_reg_true {a : BeamArg} (h : beam.validate.is_reg a = ok true) : IsReg a := by
  unfold beam.validate.is_reg at h
  cases a
  all_goals first
    | trivial
    | (exfalso; have h2 : false = true := Result.ok_injective h; cases h2)

theorem native_record_source_ok_true {ins : BeamInstr}
    (h : beam.validate.native_record_source_ok ins = ok true)
    (op : ins.opcode.val = 186 ∨ ins.opcode.val = 187 ∨ ins.opcode.val = 190) :
    ∀ a, ins.args.val[1]? = some a → IsReg a := by
  intro a ha
  unfold beam.validate.native_record_source_ok at h
  have read : ∀ h' : (alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice BeamArg)
      ins.args 1#usize >>= beam.validate.is_reg) = ok true, IsReg a := by
    intro h'
    obtain ⟨b, hb, h'⟩ := (bind_tc_ok_iff _ _ _).mp h'
    rw [show ins.args.val[1]? = some b by simpa using vec_index_some hb] at ha
    cases Option.some.inj ha
    exact is_reg_true h'
  rcases op with o | o | o
  · rw [bne_false o 186#u16 rfl] at h
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    exact read h
  · have n186 : (ins.opcode != 186#u16) = true := by
      simp only [bne_iff_ne, ne_eq]; intro e; rw [e] at o; simp at o
    rw [n186, bne_false o 187#u16 rfl] at h
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    exact read h
  · have n186 : (ins.opcode != 186#u16) = true := by
      simp only [bne_iff_ne, ne_eq]; intro e; rw [e] at o; simp at o
    have n187 : (ins.opcode != 187#u16) = true := by
      simp only [bne_iff_ne, ne_eq]; intro e; rw [e] at o; simp at o
    rw [n186, n187, bne_false o 190#u16 rfl] at h
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    exact read h

theorem record_scope_ok_true {ins : BeamInstr} (h : beam.validate.record_scope_ok ins = ok true)
    (op : ins.opcode.val = 190) :
    ∀ a, ins.args.val[2]? = some a → ∃ i, a = .Atom i := by
  intro a ha
  unfold beam.validate.record_scope_ok at h
  rw [bne_false op 190#u16 rfl] at h
  simp only [Bool.false_eq_true, ↓reduceIte] at h
  obtain ⟨b, hb, h⟩ := (bind_tc_ok_iff _ _ _).mp h
  rw [show ins.args.val[2]? = some b by simpa using vec_index_some hb] at ha
  cases Option.some.inj ha
  cases a
  all_goals first
    | exact ⟨_, rfl⟩
    | (exfalso; have h2 : false = true := Result.ok_injective h; cases h2)

/-! ### `init_yregs` -/

theorem all_y_regs_loop_true {regs : Slice BeamArg} :
    ∀ (fuel : Nat) (b : Bool) (k : Usize), regs.val.length - k.val = fuel →
      beam.validate.all_y_regs_loop regs b k = ok true →
      ∀ j (hj : j < regs.val.length), k.val ≤ j → (yRegister regs.val[j]).isSome := by
  intro fuel
  induction fuel using Nat.strong_induction_on with
  | _ fuel ih =>
  intro b k hfuel h j hj hk
  unfold beam.validate.all_y_regs_loop at h
  have hlt : k < Slice.len regs := by
    show k.val < (Slice.len regs).val
    rw [Slice.len_val]; simp only [Slice.length]; omega
  simp only [hlt, ↓reduceIte] at h
  obtain ⟨a, ha, h⟩ := (bind_tc_ok_iff _ _ _).mp h
  have ha' : a = regs.val[k.val] :=
    of_spec (Slice.index_usize_spec regs k (by simp only [Slice.length]; omega)) ha
  obtain ⟨c, hc, h⟩ := (bind_tc_ok_iff _ _ _).mp h
  split at h
  · rename_i ctrue
    obtain ⟨k1, hk1, h⟩ := (bind_tc_ok_iff _ _ _).mp h
    have nk := add_one_val hk1
    rcases Nat.eq_or_lt_of_le hk with same | later
    · subst same
      have c2 : c = true := by simpa using ctrue
      rw [c2, ha'] at hc
      unfold beam.validate.is_small_y_reg at hc
      revert hc
      cases regs.val[k.val]
      all_goals first
        | (intro hc; have h2 : false = true := Result.ok_injective hc; cases h2)
        | skip
      rename_i r
      intro hc
      have lt : r < beam.MAX_REG := by
        have := Result.ok_injective hc
        simpa using this
      have lt' : r.val < 1024 := by
        have : r.val < beam.MAX_REG.val := lt
        rw [beam.MAX_REG] at this; simpa using this
      simp [yRegister, lt']
    · exact ih (regs.val.length - k1.val) (by omega) b k1 rfl h j hj (by omega)
  · exfalso
    unfold beam.validate.all_y_regs_loop at h
    have : ¬ Slice.len regs < Slice.len regs := by
      intro c; exact absurd c (by show ¬ (Slice.len regs).val < (Slice.len regs).val; omega)
    simp only [this, ↓reduceIte] at h
    have := Result.ok_injective h
    simp at this

theorem init_yregs_ok_true {ins : BeamInstr} (h : beam.validate.init_yregs_ok ins = ok true)
    (op : ins.opcode.val = 172) :
    ∀ regs, ins.args.val[0]? = some (.List regs) → ∀ r ∈ regs.val, (yRegister r).isSome := by
  intro regs hr r rm
  unfold beam.validate.init_yregs_ok at h
  rw [show beam.opcodes.OP_INIT_YREGS = 172#u16 by rw [beam.opcodes.OP_INIT_YREGS],
    bne_false op 172#u16 rfl] at h
  simp only [Bool.false_eq_true, ↓reduceIte] at h
  obtain ⟨b, hb, h⟩ := (bind_tc_ok_iff _ _ _).mp h
  rw [show ins.args.val[0]? = some b by simpa using vec_index_some hb] at hr
  cases Option.some.inj hr
  try dsimp only at h
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem rm
  have := all_y_regs_loop_true _ true 0#usize rfl h j (by simpa using hj) (by simp)
  simpa using this

/-! ### Heap needs -/

theorem heap_need_loop_go {items : alloc.vec.Vec (U32 × U32)} :
    ∀ (fuel : Nat) (sum : U64) (b : Bool) (k : Usize) (s : U64),
      items.val.length - k.val = fuel →
      beam.validate.heap_need_loop items sum b k = ok (s, true) →
      allocationWords.go (items.val.drop k.val) sum.val = some s.val := by
  intro fuel
  induction fuel using Nat.strong_induction_on with
  | _ fuel ih =>
  intro sum b k s hfuel h
  unfold beam.validate.heap_need_loop at h
  by_cases hin : k < alloc.vec.Vec.len items
  · have hin' : k.val < items.val.length := by
      have : k.val < (alloc.vec.Vec.len items).val := hin
      rw [alloc.vec.Vec.len_val] at this; simpa [alloc.vec.Vec.length] using this
    simp only [hin, ↓reduceIte] at h
    -- a branch that clears the flag ends with `false`
    have stops : ∀ s0, beam.validate.heap_need_loop items s0 false (alloc.vec.Vec.len items) ≠
        ok (s, true) := by
      intro s0 e
      unfold beam.validate.heap_need_loop at e
      have : ¬ alloc.vec.Vec.len items < alloc.vec.Vec.len items := by
        intro c; exact absurd c (by
          show ¬ (alloc.vec.Vec.len items).val < (alloc.vec.Vec.len items).val; omega)
      simp only [this, ↓reduceIte] at e
      have := Result.ok_injective e
      simp at this
    obtain ⟨⟨kind, number⟩, hkn, h⟩ := (bind_tc_ok_iff _ _ _).mp h
    have hknv : items.val[k.val]? = some (kind, number) := vec_index_some hkn
    have drop : items.val.drop k.val = (kind, number) :: items.val.drop (k.val + 1) := by
      rw [List.drop_eq_getElem_cons hin']
      congr 1
      rw [List.getElem?_eq_getElem hin'] at hknv
      exact Option.some.inj hknv
    try dsimp only at h
    obtain ⟨size, hsize, h⟩ := (bind_tc_ok_iff _ _ _).mp h
    have sizev : (size.val = 1 ∧ kind.val = 0) ∨ (size.val = 2 ∧ (kind.val = 1 ∨ kind.val = 2)) ∨
        (size.val = 0 ∧ 3 ≤ kind.val) := by
      split at hsize
      · rename_i k0
        rw [← Result.ok_injective hsize]
        exact .inl ⟨rfl, by rw [k0]; rfl⟩
      · rename_i k0
        have k0' : kind.val ≠ 0 := fun e => k0 (UScalar.eq_of_val_eq (by simpa using e))
        split at hsize
        · rename_i k1
          rw [← Result.ok_injective hsize]
          exact .inr (.inl ⟨rfl, .inl (by rw [k1]; rfl)⟩)
        · rename_i k1
          have k1' : kind.val ≠ 1 := fun e => k1 (UScalar.eq_of_val_eq (by simpa using e))
          split at hsize
          · rename_i k2
            rw [← Result.ok_injective hsize]
            exact .inr (.inl ⟨rfl, .inr (by rw [k2]; rfl)⟩)
          · rename_i k2
            have k2' : kind.val ≠ 2 := fun e => k2 (UScalar.eq_of_val_eq (by simpa using e))
            rw [← Result.ok_injective hsize]
            exact .inr (.inr ⟨rfl, by omega⟩)
    split at h
    · exact absurd h (stops _)
    · rename_i nz
      have nz' : size.val ≠ 0 := fun e => nz (UScalar.eq_of_val_eq (by simpa using e))
      obtain ⟨i1, hi1, h⟩ := (bind_tc_ok_iff _ _ _).mp h
      have i1v : i1.val = number.val := by
        rw [← Result.ok_injective hi1]
        exact UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by scalar_tac)
      obtain ⟨i2, hi2, h⟩ := (bind_tc_ok_iff _ _ _).mp h
      have i2v : i2.val = 715827882 := by
        obtain ⟨z, hz, zv⟩ := UScalar.div_spec (2147483647#u64) (y := 3#u64) (by decide)
        rw [hz] at hi2
        cases Result.ok_injective hi2
        rw [zv]; rfl
      split at h
      · exact absurd h (stops _)
      · rename_i small
        have small' : number.val ≤ 715827882 := by
          have : ¬ i1.val > i2.val := small
          omega
        obtain ⟨i3, hi3, h⟩ := (bind_tc_ok_iff _ _ _).mp h
        have i3v : i3.val = number.val := by
          rw [← Result.ok_injective hi3]
          exact UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by scalar_tac)
        obtain ⟨i4, hi4, h⟩ := (bind_tc_ok_iff _ _ _).mp h
        have i4v := mul_val' hi4
        obtain ⟨sum1, hsum1, h⟩ := (bind_tc_ok_iff _ _ _).mp h
        have sum1v := add_val' hsum1
        split at h
        · exact absurd h (stops _)
        · rename_i fits
          have fits' : sum1.val ≤ 2147483647 := by
            have : ¬ sum1.val > 2147483647 := fits
            omega
          obtain ⟨k1, hk1, h⟩ := (bind_tc_ok_iff _ _ _).mp h
          have nk := add_one_val hk1
          have rest := ih (items.val.length - k1.val) (by omega) sum1 b k1 s rfl h
          rw [drop]
          rw [nk] at rest
          have nb : ¬ number.val > 2147483647 / 3 := by omega
          rcases sizev with ⟨s1, kv⟩ | ⟨s2, kv⟩ | ⟨s0, _⟩
          · have hs : sum.val + 1 * number.val = sum1.val := by rw [sum1v, i4v, i3v, s1]
            simp only [allocationWords.go, nb, ↓reduceIte, kv]
            change (if sum.val + 1 * number.val > 2147483647 then none
              else allocationWords.go (items.val.drop (k.val + 1)) (sum.val + 1 * number.val)) = _
            rw [hs, if_neg (by omega)]
            exact rest
          · have hs : sum.val + 2 * number.val = sum1.val := by rw [sum1v, i4v, i3v, s2]
            rcases kv with kv | kv <;>
            · simp only [allocationWords.go, nb, ↓reduceIte, kv]
              change (if sum.val + 2 * number.val > 2147483647 then none
                else allocationWords.go (items.val.drop (k.val + 1)) (sum.val + 2 * number.val)) = _
              rw [hs, if_neg (by omega)]
              exact rest
          · omega
  · have hin' : ¬ k.val < items.val.length := by
      intro c; apply hin
      show k.val < (alloc.vec.Vec.len items).val
      rw [alloc.vec.Vec.len_val]; simpa [alloc.vec.Vec.length] using c
    simp only [hin, ↓reduceIte] at h
    have e := Result.ok_injective h
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, _⟩ := e
    rw [List.drop_eq_nil_of_le (by omega)]
    rfl

theorem heap_need_some {a : BeamArg} {s : U64} (h : beam.validate.heap_need a = ok (some s)) :
    (heapNeed a).isSome := by
  unfold beam.validate.heap_need at h
  cases a
  all_goals try dsimp only at h
  all_goals try (have h2 := Result.ok_injective h; simp at h2; done)
  · rename_i items
    split at h
    · simp at h
    · rename_i small
      have small' : items.val.length ≤ 3 := by
        have : ¬ (alloc.vec.Vec.len items).val > 3 := small
        rw [alloc.vec.Vec.len_val] at this; simpa [alloc.vec.Vec.length] using this
      obtain ⟨⟨sum, flag⟩, hl, h⟩ := (bind_tc_ok_iff _ _ _).mp h
      cases flag
      · simp at h
      · have e : sum = s := by simpa using h
        subst e
        have := heap_need_loop_go _ 0#u64 true 0#usize sum rfl hl
        simp only [heapNeed, allocationWords, small', ↓reduceIte]
        have e0 : allocationWords.go items.val 0 = some sum.val := by simpa using this
        rw [e0]; rfl
  · simp [heapNeed]

theorem heap_need_ok_true {ins : BeamInstr} (h : beam.validate.heap_need_ok ins = ok true) :
    (ins.opcode.val = 13 → ∀ a, ins.args.val[1]? = some a → (heapNeed a).isSome) ∧
    (ins.opcode.val = 16 → ∀ a, ins.args.val[0]? = some a → (heapNeed a).isSome) := by
  unfold beam.validate.heap_need_ok at h
  rw [show beam.opcodes.OP_ALLOCATE_HEAP = 13#u16 by rw [beam.opcodes.OP_ALLOCATE_HEAP],
    show beam.opcodes.OP_TEST_HEAP = 16#u16 by rw [beam.opcodes.OP_TEST_HEAP]] at h
  refine ⟨fun op a ha => ?_, fun op a ha => ?_⟩
  · have e : ins.opcode = 13#u16 := UScalar.eq_of_val_eq (by rw [op]; rfl)
    simp only [e, ↓reduceIte] at h
    obtain ⟨b, hb, h⟩ := (bind_tc_ok_iff _ _ _).mp h
    rw [show ins.args.val[1]? = some b by simpa using vec_index_some hb] at ha
    cases Option.some.inj ha
    obtain ⟨o, ho, h⟩ := (bind_tc_ok_iff _ _ _).mp h
    cases o with
    | none => simp [core.option.Option.is_some] at h
    | some s => exact heap_need_some ho
  · have e : ins.opcode = 16#u16 := UScalar.eq_of_val_eq (by rw [op]; rfl)
    have n13 : ¬ (16#u16 : U16) = 13#u16 := by decide
    simp only [e, n13, ↓reduceIte] at h
    obtain ⟨b, hb, h⟩ := (bind_tc_ok_iff _ _ _).mp h
    rw [show ins.args.val[0]? = some b by simpa using vec_index_some hb] at ha
    cases Option.some.inj ha
    obtain ⟨o, ho, h⟩ := (bind_tc_ok_iff _ _ _).mp h
    cases o with
    | none => simp [core.option.Option.is_some] at h
    | some s => exact heap_need_some ho

end BeamcProofs.Frontend
