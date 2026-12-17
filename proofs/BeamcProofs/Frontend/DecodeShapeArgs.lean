/-
The operand facts of a decoded module (`crates/beamc-core/src/beam/validate.rs`):
- every operand `check_args_ranges` accepted is in range (`ArgInRange`, from the per-operand
  lemmas `validate.check_arg_ranges_*` of `BeamcProofs.Frontend`);
- every label `check_labels` marks as defined is the operand of a `label` instruction
  (`define_labels`), so it resolves through `Frontend.target`;
- every instruction has the operand count of its opcode in OTP 29's table (`op_info`).
-/
import BeamcProofs.Frontend.DecodeShapePreds
import BeamcProofs.Frontend.DecodeToFullBeam

namespace BeamcProofs.Frontend

open Aeneas Aeneas.Std Result beamc_core beam

theorem of_spec {α} {x : Result α} {P : α → Prop} (s : WP.spec x P) {v : α}
    (h : x = ok v) : P v := by
  rw [h] at s
  exact (WP.spec_ok v).mp s

/-! ### Operand ranges -/

/-- What `check_arg_ranges` establishes about one operand (a nested list is checked entry by
entry, which `check_args_ranges_all` does not restate). -/
def ArgInRange (m : BeamModule) (defined : Slice Bool) : BeamArg → Prop
  | .Atom i => i.val < m.atoms.length
  | .XReg r | .YReg r | .FReg r => r.val < 1024
  | .TypedReg r _ _ => r.val < 1024
  | .Label l => l.val = 0 ∨ ∃ h : l.val < defined.length, defined.val[l.val]'h = true
  | .LiteralRef i => i.val < m.literals.length
  | .BigInt b => b.val ≠ []
  | _ => True

theorem check_arg_ranges_bigint {m : BeamModule} {defined : Slice Bool} {b : alloc.vec.Vec U8}
    {depth : U32} (h : beam.validate.check_arg_ranges m defined (.BigInt b) depth = ok (.Ok ())) :
    b.val ≠ [] := by
  unfold beam.validate.check_arg_ranges at h
  obtain ⟨e, he, h⟩ := (bind_tc_ok_iff _ _ _).mp h
  have ev : e = decide (b.val.length = 0) := by
    have := Result.ok_injective he
    rw [← this]
  split at h
  · exfalso
    obtain ⟨_, _, h⟩ := (bind_tc_ok_iff _ _ _).mp h
    simp at h
  · rename_i ne
    intro hb
    apply ne
    rw [ev, hb]; rfl

theorem check_arg_ranges_in_range {m : BeamModule} {defined : Slice Bool} {a : BeamArg}
    {depth : U32} (h : beam.validate.check_arg_ranges m defined a depth = ok (.Ok ())) :
    ArgInRange m defined a := by
  cases a
  all_goals first
    | exact of_spec (beam.validate.check_arg_ranges_atom _ _ _ _) h rfl
    | exact of_spec (beam.validate.check_arg_ranges_xreg _ _ _ _) h rfl
    | exact of_spec (beam.validate.check_arg_ranges_yreg _ _ _ _) h rfl
    | exact of_spec (beam.validate.check_arg_ranges_freg _ _ _ _) h rfl
    | exact of_spec (beam.validate.check_arg_ranges_typedreg _ _ _ _ _ _) h rfl
    | exact of_spec (beam.validate.check_arg_ranges_literal _ _ _ _) h rfl
    | exact of_spec (beam.validate.check_arg_ranges_label _ _ _ _) h rfl
    | exact check_arg_ranges_bigint h
    | trivial

/-- The loop of `check_args_ranges` ends without an error only if `check_arg_ranges` accepted
every operand from `k` on. -/
theorem check_args_ranges_loop_none {m : BeamModule} {defined : Slice Bool}
    {args : Slice BeamArg} {depth : U32} :
    ∀ (n : Nat) (err : Option CompileError) (k : Usize), args.val.length - k.val = n →
      beam.validate.check_args_ranges_loop m defined args depth err k = ok none →
      ∀ j (hj : j < args.val.length), k.val ≤ j →
        beam.validate.check_arg_ranges m defined args.val[j] depth = ok (.Ok ()) := by
  intro n
  induction n with
  | zero => intro err k hn _ j hj hk; omega
  | succ n ih =>
    intro err k hn h j hj hk
    have hlt : k < Slice.len args := by
      show k.val < (Slice.len args).val
      rw [Slice.len_val]; simp only [Slice.length]; omega
    unfold beam.validate.check_args_ranges_loop at h
    simp only [hlt, ↓reduceIte] at h
    obtain ⟨a, ha, h⟩ := (bind_tc_ok_iff _ _ _).mp h
    have ha' : a = args.val[k.val] :=
      of_spec (Slice.index_usize_spec args k (by simp only [Slice.length]; omega)) ha
    obtain ⟨r, hr, h⟩ := (bind_tc_ok_iff _ _ _).mp h
    cases r with
    | Err ce =>
      try simp only at h
      unfold beam.validate.check_args_ranges_loop at h
      simp at h
    | Ok u =>
      try simp only at h
      obtain ⟨k1, hk1, h⟩ := (bind_tc_ok_iff _ _ _).mp h
      have next := add_one_val hk1
      rcases Nat.eq_or_lt_of_le hk with same | later
      · subst same
        subst ha'
        cases u
        exact hr
      · exact ih err k1 (by omega) h j hj (by omega)

/-- `check_args_ranges` succeeds only if every operand is in range. -/
theorem check_args_ranges_all {m : BeamModule} {defined : Slice Bool} {args : Slice BeamArg}
    {depth : U32} {r : Unit}
    (h : beam.validate.check_args_ranges m defined args depth = ok (.Ok r)) :
    ∀ a ∈ args.val, ArgInRange m defined a := by
  unfold beam.validate.check_args_ranges at h
  obtain ⟨err, run, h⟩ := (bind_tc_ok_iff _ _ _).mp h
  cases err with
  | some ce => simp at h
  | none =>
    intro a member
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem member
    exact check_arg_ranges_in_range
      (check_args_ranges_loop_none _ none 0#usize rfl run j hj (by simp))

/-- The items of an operand list the validator accepted are in range too. -/
theorem check_arg_ranges_list_items {m : BeamModule} {defined : Slice Bool}
    {items : alloc.vec.Vec BeamArg} {depth : U32}
    (h : beam.validate.check_arg_ranges m defined (.List items) depth = ok (.Ok ())) :
    ∀ a ∈ items.val, ArgInRange m defined a := by
  unfold beam.validate.check_arg_ranges at h
  split at h
  · obtain ⟨_, _, h⟩ := (bind_tc_ok_iff _ _ _).mp h
    simp at h
  · obtain ⟨_, _, h⟩ := (bind_tc_ok_iff _ _ _).mp h
    intro a am
    have dv : (alloc.vec.Vec.deref items).val = items.val := by
      show (Slice.from items.val items.property).val = items.val
      rw [Slice.from_val]
    exact check_args_ranges_all (args := alloc.vec.Vec.deref items) h a (by rw [dv]; exact am)

/-! ### Defined labels -/

/-- A label number that a `label` instruction of the module defines. -/
def LabelDefined (m : BeamModule) (l : Nat) : Prop :=
  ∃ ins ∈ m.code.val, ins.opcode = beam.opcodes.OP_LABEL ∧
    ∃ v : U64, ins.args.val[0]? = some (.Unsigned v) ∧ v.val = l

/-- `label_def` accepts a `label` instruction only with a nonzero unsigned label below the
count. -/
theorem label_def_ok {ins : BeamInstr} {lc : U32} {d : Slice Bool} {v : U64}
    (h : beam.validate.label_def ins lc d = ok (.Ok v)) :
    ins.args.val[0]? = some (.Unsigned v) ∧ v.val < lc.val ∧ v.val ≠ 0 := by
  unfold beam.validate.label_def at h
  obtain ⟨e, _, h⟩ := (bind_tc_ok_iff _ _ _).mp h
  split at h
  · obtain ⟨_, _, h⟩ := (bind_tc_ok_iff _ _ _).mp h; simp at h
  obtain ⟨a, ha, h⟩ := (bind_tc_ok_iff _ _ _).mp h
  have ha' := vec_index_some ha
  cases a
  all_goals try (dsimp only at h)
  all_goals try (obtain ⟨_, _, h⟩ := (bind_tc_ok_iff _ _ _).mp h; simp at h; done)
  rename_i x
  split at h
  · obtain ⟨_, _, h⟩ := (bind_tc_ok_iff _ _ _).mp h; simp at h
  · rename_i nz0
    obtain ⟨i, hi, h⟩ := (bind_tc_ok_iff _ _ _).mp h
    split at h
    · obtain ⟨_, _, h⟩ := (bind_tc_ok_iff _ _ _).mp h; simp at h
    · rename_i below
      obtain ⟨i1, _, h⟩ := (bind_tc_ok_iff _ _ _).mp h
      obtain ⟨b, _, h⟩ := (bind_tc_ok_iff _ _ _).mp h
      split at h
      · obtain ⟨_, _, h⟩ := (bind_tc_ok_iff _ _ _).mp h; simp at h
      · have e := core.result.Result.Ok.inj (Result.ok_injective h)
        subst e
        refine ⟨ha', ?_, fun h0 => nz0 (UScalar.eq_of_val_eq (by simpa using h0))⟩
        have hi' : i = UScalar.cast .U64 lc := (Result.ok_injective hi).symm
        subst hi'
        have hv : x.val < (UScalar.cast .U64 lc).val := by scalar_tac
        rw [UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by scalar_tac)] at hv
        exact hv

/-- The loop of `define_labels`: a label marked at the end was marked at the start or is
defined by a `label` instruction. -/
theorem define_labels_loop_defined {m : BeamModule} :
    ∀ (n : Nat) (d : Slice Bool) (err : Option CompileError) (i : Usize) (d' : Slice Bool),
      m.code.val.length - i.val = n →
      beam.validate.define_labels_loop m d err i = ok (d', none) →
      ∀ l, d'.val[l]? = some true → d.val[l]? = some true ∨ LabelDefined m l := by
  intro n
  induction n with
  | zero =>
    intro d err i d' hn h l hl
    have hge : ¬ i < alloc.vec.Vec.len m.code := by
      intro c
      have : i.val < (alloc.vec.Vec.len m.code).val := c
      rw [alloc.vec.Vec.len_val] at this; simp only [alloc.vec.Vec.length] at this; omega
    unfold beam.validate.define_labels_loop at h
    simp only [hge, ↓reduceIte] at h
    have e := (Prod.mk.inj (Result.ok_injective h)).1
    subst e
    exact .inl hl
  | succ n ih =>
    intro d err i d' hn h l hl
    have hlt : i < alloc.vec.Vec.len m.code := by
      show i.val < (alloc.vec.Vec.len m.code).val
      rw [alloc.vec.Vec.len_val]; simp only [alloc.vec.Vec.length]; omega
    unfold beam.validate.define_labels_loop at h
    simp only [hlt, ↓reduceIte] at h
    obtain ⟨bi, hbi, h⟩ := (bind_tc_ok_iff _ _ _).mp h
    have mem : bi ∈ m.code.val := List.mem_of_getElem? (vec_index_some hbi)
    split at h
    · rename_i isLabel
      obtain ⟨r, hr, h⟩ := (bind_tc_ok_iff _ _ _).mp h
      cases r with
      | Err ce =>
        try simp only at h
        unfold beam.validate.define_labels_loop at h
        simp at h
      | Ok v =>
        try simp only at h
        obtain ⟨i2, hi2, h⟩ := (bind_tc_ok_iff _ _ _).mp h
        obtain ⟨s, hs, h⟩ := (bind_tc_ok_iff _ _ _).mp h
        obtain ⟨i3, hi3, h⟩ := (bind_tc_ok_iff _ _ _).mp h
        have next := add_one_val hi3
        obtain ⟨arg0, bound, -⟩ := label_def_ok hr
        have i2v : i2.val = v.val := by
          have e : i2 = UScalar.cast .Usize v := (Result.ok_injective hi2).symm
          subst e
          exact UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by scalar_tac)
        have sval : s.val = d.val.set i2.val true := by
          unfold Slice.update at hs
          split at hs
          · simp at hs
          · rw [← Result.ok_injective hs]
            simp [Slice.from_val]
        rcases ih s err i3 d' (by omega) h l hl with marked | defd
        · by_cases eq : l = v.val
          · exact .inr ⟨bi, mem, isLabel, v, arg0, eq.symm⟩
          · left
            rw [sval, List.getElem?_set_ne (by omega)] at marked
            exact marked
        · exact .inr defd
    · obtain ⟨i2, hi2, h⟩ := (bind_tc_ok_iff _ _ _).mp h
      have next := add_one_val hi2
      exact ih d err i2 d' (by omega) h l hl

/-- `define_labels` succeeds only after marking defined labels alone. -/
theorem define_labels_defined {m : BeamModule} {s s1 : Slice Bool} {u : Unit}
    (h : beam.validate.define_labels m s = ok (.Ok u, s1)) :
    ∀ l, s1.val[l]? = some true → s.val[l]? = some true ∨ LabelDefined m l := by
  unfold beam.validate.define_labels at h
  obtain ⟨⟨d1, err⟩, hl, h⟩ := (bind_tc_ok_iff _ _ _).mp h
  cases err with
  | some ce => simp at h
  | none =>
    try simp only at h
    have e := (Prod.mk.inj (Result.ok_injective h)).2
    subst e
    exact define_labels_loop_defined _ s none 0#usize d1 rfl hl

/-- **Every label `check_labels` marks is defined by a `label` instruction.** -/
theorem check_labels_defined {m : BeamModule} {dv : alloc.vec.Vec Bool}
    (h : beam.validate.check_labels m = ok (.Ok dv)) :
    ∀ l, dv.val[l]? = some true → LabelDefined m l := by
  unfold beam.validate.check_labels at h
  obtain ⟨b, _, h⟩ := (bind_tc_ok_iff _ _ _).mp h
  split at h
  · obtain ⟨_, _, h⟩ := (bind_tc_ok_iff _ _ _).mp h; simp at h
  split at h
  · obtain ⟨_, _, h⟩ := (bind_tc_ok_iff _ _ _).mp h
    obtain ⟨_, _, h⟩ := (bind_tc_ok_iff _ _ _).mp h; simp at h
  obtain ⟨i, _, h⟩ := (bind_tc_ok_iff _ _ _).mp h
  obtain ⟨i2, _, h⟩ := (bind_tc_ok_iff _ _ _).mp h
  split at h
  · obtain ⟨_, _, h⟩ := (bind_tc_ok_iff _ _ _).mp h
    obtain ⟨_, _, h⟩ := (bind_tc_ok_iff _ _ _).mp h; simp at h
  obtain ⟨i3, _, h⟩ := (bind_tc_ok_iff _ _ _).mp h
  obtain ⟨d0, hd0, h⟩ := (bind_tc_ok_iff _ _ _).mp h
  obtain ⟨⟨s, back⟩, hsb, h⟩ := (bind_tc_ok_iff _ _ _).mp h
  have hp : (s, back) = alloc.vec.Vec.deref_mut d0 := (Result.ok_injective hsb).symm
  have hs : s = (alloc.vec.Vec.deref_mut d0).1 := by rw [← hp]
  have hback : back = (alloc.vec.Vec.deref_mut d0).2 := by rw [← hp]
  try dsimp only at h
  obtain ⟨⟨r, s1⟩, hr, h⟩ := (bind_tc_ok_iff _ _ _).mp h
  try dsimp only at h
  obtain ⟨cf, hcf, h⟩ := (bind_tc_ok_iff _ _ _).mp h
  rcases branch_ok_cases hcf with ⟨v, rfl, rfl⟩ | ⟨e, rfl, rfl⟩
  · try dsimp only at h
    have hd0' : d0.val = (alloc.vec.Vec.new Bool).val.resize i3.val false :=
      of_spec (alloc.vec.Vec.resize_spec _ _ _ _ rfl) hd0
    have e := core.result.Result.Ok.inj (Result.ok_injective h)
    intro l hl0
    have hl : s1.val[l]? = some true := by
      rw [← e, hback] at hl0
      exact hl0
    rcases define_labels_defined hr l hl with marked | defd
    · exfalso
      have m2 : d0.val[l]? = some true := by
        rw [hs] at marked
        first | exact marked | simpa [alloc.vec.Vec.deref_mut, alloc.vec.Vec.slice] using marked
      simp only [hd0', alloc.vec.Vec.new, List.resize] at m2
      simp [List.getElem?_replicate] at m2
    · exact defd
  · exact absurd h (from_residual_ne_ok _ _ _)

/-! ### Operand counts -/

/-- `check_instr_operands` accepts an instruction only with the operand count of its opcode. -/
theorem check_instr_operands_arity {m : BeamModule} {defined : Slice Bool} {ins : BeamInstr}
    (h : beam.validate.check_instr_operands m defined ins = ok (.Ok ())) :
    ∃ oi, beam.opcodes.op_info (UScalar.cast .U32 ins.opcode) = ok (some oi) ∧
      ins.args.val.length = oi.arity.val := by
  unfold beam.validate.check_instr_operands at h
  obtain ⟨i, hi, h⟩ := (bind_tc_ok_iff _ _ _).mp h
  have hi' : i = UScalar.cast .U32 ins.opcode := (Result.ok_injective hi).symm
  subst hi'
  obtain ⟨o, ho, h⟩ := (bind_tc_ok_iff _ _ _).mp h
  cases o with
  | none =>
    try simp only at h
    obtain ⟨_, _, h⟩ := (bind_tc_ok_iff _ _ _).mp h
    obtain ⟨_, _, h⟩ := (bind_tc_ok_iff _ _ _).mp h
    simp at h
  | some oi =>
    try simp only at h
    split at h
    · obtain ⟨_, _, h⟩ := (bind_tc_ok_iff _ _ _).mp h
      obtain ⟨_, _, h⟩ := (bind_tc_ok_iff _ _ _).mp h
      simp at h
    · obtain ⟨i2, hi2, h⟩ := (bind_tc_ok_iff _ _ _).mp h
      have hi2' : i2 = UScalar.cast .Usize oi.arity := (Result.ok_injective hi2).symm
      subst hi2'
      split at h
      · obtain ⟨_, _, h⟩ := (bind_tc_ok_iff _ _ _).mp h
        obtain ⟨_, _, h⟩ := (bind_tc_ok_iff _ _ _).mp h
        simp at h
      · rename_i same
        refine ⟨oi, ho, ?_⟩
        simp only [bne_iff_ne, ne_eq, Decidable.not_not] at same
        have e := congrArg UScalar.val same
        rw [alloc.vec.Vec.len_val] at e
        simp only [alloc.vec.Vec.length] at e
        rw [e, UScalar.cast_val_mod_pow_of_inBounds_eq]
        scalar_tac

private theorem lookupOpcode (op : U32) (index : Usize) (info : beam.opcodes.OpInfo)
    (nonzero : op ≠ 0#u32) (supported : ¬op > beam.opcodes.MAX_GENERIC_OPCODE)
    (cast : UScalar.cast .Usize op = index)
    (read : Array.index_usize beam.opcodes.OPCODES index = ok info) :
    beam.opcodes.op_info op = ok (some info) := by
  rw [beam.opcodes.op_info, ite_eq_right nonzero, ite_eq_right supported, cast]
  change Aeneas.Std.bind (ok index) _ = _
  rw [bind_ok, read, bind_ok]

set_option maxRecDepth 4096 in
private theorem opInfoLabel :
    beam.opcodes.op_info 1#u32 = ok (some
      { «name» := toStr "label", arity := 1#u8, spec := toStr "U", obsolete := false }) := by
  apply lookupOpcode _ 1#usize
  · scalar_tac
  · rw [beam.opcodes.MAX_GENERIC_OPCODE]
    scalar_tac
  · apply UScalar.eq_of_val_eq
    simp
  · unfold beam.opcodes.OPCODES
    rfl

/-- A defined label whose `label` instruction has the operand count of its opcode resolves
through the reference front end's label table. -/
theorem labelDefined_target {m : BeamModule} {l : Nat}
    (arity : ∀ ins ∈ m.code.val, ∃ oi, beam.opcodes.op_info (UScalar.cast .U32 ins.opcode) =
      ok (some oi) ∧ ins.args.val.length = oi.arity.val)
    (h : LabelDefined m l) : ∃ index, target m l = some index ∧ index < m.code.val.length := by
  obtain ⟨ins, mem, isLabel, v, arg0, rfl⟩ := h
  obtain ⟨oi, hoi, len⟩ := arity ins mem
  have op1 : UScalar.cast .U32 ins.opcode = 1#u32 := by
    apply UScalar.eq_of_val_eq
    rw [isLabel, beam.opcodes.OP_LABEL]
    simp
  rw [op1, opInfoLabel] at hoi
  have e := Option.some.inj (Result.ok_injective hoi)
  subst e
  have opv : ins.opcode.val = 1 := by
    rw [isLabel, beam.opcodes.OP_LABEL]; rfl
  obtain ⟨a, ha⟩ := List.length_eq_one_iff.mp (by simpa using len)
  rw [ha] at arg0
  simp only [List.getElem?_cons_zero, Option.some.injEq] at arg0
  subst arg0
  have lab : labelAt ins = some v.val := by
    simp [labelAt, opv, ha]
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem mem
  have isSome : (target m v.val).isSome := by
    unfold target labels
    rw [List.lookup_isSome_iff]
    refine ⟨(v.val, j), ?_, by simp⟩
    rw [List.mem_filterMap]
    exact ⟨(m.code.val[j], j), List.mk_mem_zipIdx_iff_getElem?.mpr (by simp [hj]), by simp [lab]⟩
  obtain ⟨index, hindex⟩ := Option.isSome_iff_exists.mp isSome
  refine ⟨index, hindex, ?_⟩
  obtain ⟨before, after, hsplit, _⟩ := List.lookup_eq_some_iff.mp hindex
  have hm : (v.val, index) ∈ labels m := by simp [hsplit]
  rw [labels, List.mem_filterMap] at hm
  obtain ⟨⟨ins', k⟩, hk, ho⟩ := hm
  have hk' := List.mk_mem_zipIdx_iff_getElem?.mp hk
  cases hl : labelAt ins' with
  | none => simp [hl] at ho
  | some named =>
    simp only [hl, Option.map_some, Option.some.injEq, Prod.mk.injEq] at ho
    obtain ⟨_, rfl⟩ := ho
    exact (List.getElem?_eq_some_iff.mp hk').1

end BeamcProofs.Frontend
