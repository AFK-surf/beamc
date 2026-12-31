/-
`FRAGMENT-DECIDE`, third batch: `S4` `bs_create_bin` and `S5` `bs_match`. In the certified build
`validate::check_fragment` accepts a `bs_create_bin` only when its segment list is made of whole
six-operand segments of the kinds the reference front end lowers (`segments_ok`), and a `bs_match`
only when its command list parses into commands whose operands have the shapes the lowering needs
(`match_commands_ok`, `crates/beamc-core/src/beam/validate.rs`). With the operand kinds and ranges
`validate_module` checks (the items of an operand list are range-checked too), such an
instruction lowers under the reference front end (`GroupLowers`).
-/
import BeamcProofs.Top.FragmentShapes
import BeamcProofs.ScalarEval

namespace BeamcProofs.Top.Loader

open Aeneas Aeneas.Std Result beamc_core beam
open BeamcProofs.Spec FullMachine
open BeamcProofs.Frontend
open BeamcProofs.Sim.BeamToSsa
open private lowerSingle lowerFloat lowerComparison lowerBits lowerStructured lowerBitsExtra
  lowerBinSegments lowerBinSegment atomName nonnegativeImmediate stringBytes bitsFlags
  matchCommands lowerMatchCommand from BeamcProofs.Frontend.DecodeInstructions

/-! ### Reading the validator's index loops -/

/-- `let i ← k + N; let x ← s[i]; g x` succeeded: `g` ran on `s[k + N]`. -/
private theorem peel_at {β} {s : Slice BeamArg} {k N : Usize} {n : Nat} (hN : N.val = n)
    {g : BeamArg → Result β} {y : β}
    (h : (do let i ← k + N; let x ← Slice.index_usize s i; g x) = ok y) :
    ∃ x, s.val[k.val + n]? = some x ∧ g x = ok y := by
  obtain ⟨i, hi, h⟩ := (Frontend.bind_ok_iff _ _ _).mp h
  obtain ⟨x, hx, h⟩ := (Frontend.bind_ok_iff _ _ _).mp h
  have iv := BeamcProofs.Lift.AtomTable.add_val hi
  obtain ⟨hlt, rfl⟩ := BeamcProofs.Lift.AtomTable.slice_index_ok hx
  refine ⟨_, ?_, h⟩
  rw [← hN, ← iv]
  exact List.getElem?_eq_getElem hlt

/-- `let x ← s[k]; g x` succeeded: `g` ran on `s[k]`. -/
private theorem peel_at0 {β} {s : Slice BeamArg} {k : Usize} {g : BeamArg → Result β} {y : β}
    (h : (do let x ← Slice.index_usize s k; g x) = ok y) :
    ∃ x, s.val[k.val]? = some x ∧ g x = ok y := by
  obtain ⟨x, hx, h⟩ := (Frontend.bind_ok_iff _ _ _).mp h
  obtain ⟨hlt, rfl⟩ := BeamcProofs.Lift.AtomTable.slice_index_ok hx
  exact ⟨_, List.getElem?_eq_getElem hlt, h⟩

/-- A test chain: `let b ← x; if b then k else e` went one way or the other. -/
private theorem test_split {β} {x : Result Bool} {k e : Result β} {y : β}
    (h : (do let b ← x; if b then k else e) = ok y) :
    (x = ok true ∧ k = ok y) ∨ (x = ok false ∧ e = ok y) := by
  obtain ⟨b, hb, h⟩ := (Frontend.bind_ok_iff _ _ _).mp h
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte] at h
    exact .inr ⟨hb, h⟩
  · simp only [↓reduceIte] at h
    exact .inl ⟨hb, h⟩

/-- A test chain that reached a result other than its failure value took the `then` branch. -/
private theorem test_true {β} {x : Result Bool} {k : Result β} {v y : β} (ne : v ≠ y)
    (h : (do let b ← x; if b then k else ok v) = ok y) : x = ok true ∧ k = ok y := by
  rcases test_split h with t | ⟨_, e⟩
  · exact t
  · exact absurd (Result.ok_injective e) ne

private theorem atomName_of {m : BeamModule} {a : BeamArg} (lit : String) {t : Str}
    (e : beamc_core.utf8Bytes lit = t.val) (h : beam.validate.atom_is m a t = ok true) :
    atomName m a = some lit := by
  obtain ⟨i, rfl, hi⟩ := atom_is_true lit e h
  simp [atomName, hi]

private theorem drop_cons_of {α} {l : List α} {k : Nat} {a : α} (h : l[k]? = some a) :
    l.drop k = a :: l.drop (k + 1) := by
  obtain ⟨hk, e⟩ := List.getElem?_eq_some_iff.mp h
  rw [List.drop_eq_getElem_cons hk, e]

private theorem lt_of_get {α} {l : List α} {k : Nat} {a : α} (h : l[k]? = some a) :
    k < l.length := (List.getElem?_eq_some_iff.mp h).1

private theorem usize_max_le' : Usize.max ≤ 18446744073709551615 := by
  rcases Usize.bounds_eq with h | h <;> rw [h] <;> simp [U32.max, U64.max, U32.numBits, U64.numBits]

private theorem cast_len_val' {α} (v : alloc.vec.Vec α) :
    (UScalar.cast .U64 (alloc.vec.Vec.len v)).val = v.val.length := by
  rw [UScalar.cast_val_eq]
  have hl := v.property
  have hm := usize_max_le'
  have e : (alloc.vec.Vec.len v).val = v.val.length := by simp [alloc.vec.Vec.len]
  rw [e]
  apply Nat.mod_eq_of_lt
  simp only [UScalarTy.U64_numBits_eq, Nat.reducePow]
  omega

/-! ### Operand shapes -/

private theorem nonneg_some {a : BeamArg} (h : beam.validate.nonneg_imm a = ok true) :
    ∃ n, nonnegativeImmediate a = some n ∧
      ∀ v, beam.validate.nonneg_value a = ok v → v.val = n := by
  cases a
  all_goals first
    | (exfalso; have h2 : false = true := Result.ok_injective h; cases h2)
    | skip
  · -- `LiteralInt`
    rename_i x
    have h0 : (0 : Int) ≤ x.val := by
      have := Result.ok_injective h
      simp at this
      scalar_tac
    have hb : x.val < 2 ^ 63 := by scalar_tac
    refine ⟨x.val.toNat, by simp [nonnegativeImmediate, h0], ?_⟩
    intro v hv
    simp only [beam.validate.nonneg_value] at hv
    cases Result.ok_injective hv
    rw [IScalar.hcast_val_eq]
    simp only [UScalarTy.numBits]
    omega
  · -- `Unsigned`
    rename_i x
    refine ⟨x.val, by simp [nonnegativeImmediate], ?_⟩
    intro v hv
    simp only [beam.validate.nonneg_value] at hv
    cases Result.ok_injective hv
    rfl

private theorem two63 (v : U64) (h : (do let i ← 1#u64 <<< 63#i32; ok (decide (v < i))) = ok true) :
    v.val < 2 ^ 63 := by
  simp (disch := decide) only [ushl_lit, bind_ok] at h
  have h1 := Result.ok_injective h
  simp only [decide_eq_true_eq] at h1
  have e : (⟨(1#u64 : U64).bv <<< 63⟩ : U64).val = 2 ^ 63 := by
    first | rfl | decide | simp
  have h2 : v.val < (⟨(1#u64 : U64).bv <<< 63⟩ : U64).val := h1
  rw [e] at h2
  exact h2

/-- An operand-list source: a source operand, or a `u` below `2^63` (an integer immediate). -/
private theorem list_src_true {a : BeamArg} (h : beam.validate.list_src_ok a = ok true) :
    IsSource a ∨ ∃ v : U64, a = .Unsigned v ∧ v.val < 2 ^ 63 := by
  cases a
  case Unsigned v =>
    exact .inr ⟨v, rfl, two63 v (by simpa only [beam.validate.list_src_ok] using h)⟩
  all_goals first
    | exact .inl trivial
    | (exfalso
       simp only [beam.validate.list_src_ok, beam.validate.is_source] at h
       first
         | (have h2 : false = true := Result.ok_injective h; cases h2)
         | simp at h)

private theorem reg_some' {d : BeamModule} {dv : Slice Bool} {a : BeamArg} (h : IsReg a)
    (hr : ArgInRange d dv a) : ∃ n, Frontend.register a = some n := by
  cases a <;> simp_all [IsReg, ArgInRange, Frontend.register]

/-- The equality test `=:=`: a width of at most 64 and a value below `2^width`. -/
private theorem equal_true {w v : BeamArg} (h : beam.validate.equal_ok w v = ok true) :
    ∃ wv vv : U64, w = .Unsigned wv ∧ v = .Unsigned vv ∧ wv.val ≤ 64 ∧ vv.val < 2 ^ wv.val := by
  cases w
  all_goals first
    | (exfalso; have h2 : false = true := Result.ok_injective h; cases h2)
    | skip
  rename_i wv
  cases v
  all_goals first
    | (exfalso; have h2 : false = true := Result.ok_injective h; cases h2)
    | skip
  rename_i vv
  refine ⟨wv, vv, rfl, rfl, ?_⟩
  simp only [beam.validate.equal_ok] at h
  split at h
  · rename_i le
    have le' : wv.val ≤ 64 := by scalar_tac
    refine ⟨le', ?_⟩
    split at h
    · rename_i e
      have e' : wv.val = 64 := by rw [e]; rfl
      rw [e']
      scalar_tac
    · rename_i ne
      have lt : wv.val < 64 := by
        have : wv.val ≠ 64 := fun x => ne (UScalar.eq_of_val_eq (by simpa using x))
        omega
      rw [ushl_u_ok _ _ (by simpa using lt), bind_ok] at h
      have h1 := Result.ok_injective h
      simp only [decide_eq_true_eq] at h1
      have e : (⟨(1#u64 : U64).bv <<< wv.val⟩ : U64).val = 2 ^ wv.val := by
        show ((1#u64 : U64).bv <<< wv.val).toNat = 2 ^ wv.val
        rw [BitVec.toNat_shiftLeft]
        have one : (1#u64 : U64).bv.toNat = 1 := rfl
        rw [one, Nat.one_shiftLeft]
        exact Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by omega) lt)
      have h2 : vv.val < (⟨(1#u64 : U64).bv <<< wv.val⟩ : U64).val := h1
      rw [e] at h2
      exact h2
  · have h2 : false = true := Result.ok_injective h
    cases h2

/-! ### `S4` `bs_create_bin`: one segment -/

/-- What `segment_ok` checked of the segment `s[k] … s[k + 5]`. -/
private theorem segment_facts {m : BeamModule} {s : Slice BeamArg} {k : Usize}
    (h : beam.validate.segment_ok m s k = ok true) :
    ∃ a0 a1 a2 a3 a4 a5, s.val[k.val]? = some a0 ∧ s.val[k.val + 1]? = some a1 ∧
      s.val[k.val + 2]? = some a2 ∧ s.val[k.val + 3]? = some a3 ∧
      s.val[k.val + 4]? = some a4 ∧ s.val[k.val + 5]? = some a5 ∧
      beam.validate.nonneg_imm a1 = ok true ∧ beam.validate.nonneg_imm a2 = ok true ∧
      beam.validate.flags_ok m a3 = ok true ∧
      ((atomName m a0 = some "string" ∧ ∃ off len : Nat, nonnegativeImmediate a4 = some off ∧
          nonnegativeImmediate a5 = some len ∧ off + len ≤ m.strings.val.length) ∨
        (∃ nm, atomName m a0 = some nm ∧ nm ∈ ["append", "private_append", "utf8", "utf16", "utf32"] ∧
          beam.validate.list_src_ok a4 = ok true) ∨
        (∃ nm, atomName m a0 = some nm ∧ nm ∈ ["integer", "binary", "float"] ∧
          beam.validate.list_src_ok a4 = ok true ∧ beam.validate.list_src_ok a5 = ok true)) := by
  unfold beam.validate.segment_ok at h
  obtain ⟨a1, g1, h⟩ := peel_at (by first | rfl | simp) h
  obtain ⟨n1, h⟩ := and_true h
  obtain ⟨a2, g2, h⟩ := peel_at (by first | rfl | simp) h
  obtain ⟨n2, h⟩ := and_true h
  obtain ⟨a3, g3, h⟩ := peel_at (by first | rfl | simp) h
  obtain ⟨f3, h⟩ := and_true h
  obtain ⟨a4, g4, h⟩ := peel_at (by first | rfl | simp) h
  obtain ⟨a5, g5, h⟩ := peel_at (by first | rfl | simp) h
  obtain ⟨a0, g0, h⟩ := peel_at0 h
  refine ⟨a0, a1, a2, a3, a4, a5, g0, g1, g2, g3, g4, g5, n1, n2, f3, ?_⟩
  rcases test_split h with ⟨str, h⟩ | ⟨-, h⟩
  · -- `string`
    left
    refine ⟨atomName_of "string" (by first | rfl | decide +kernel) str, ?_⟩
    obtain ⟨nv, h⟩ := and_true h
    obtain ⟨ns, h⟩ := and_true h
    obtain ⟨off, hoff, offv⟩ := nonneg_some nv
    obtain ⟨len, hlen, lenv⟩ := nonneg_some ns
    refine ⟨off, len, hoff, hlen, ?_⟩
    obtain ⟨i5, hi5, h⟩ := (Frontend.bind_ok_iff _ _ _).mp h
    try simp only [lift, bind_ok] at h
    split at h
    · rename_i le
      obtain ⟨i8, hi8, h⟩ := (Frontend.bind_ok_iff _ _ _).mp h
      try simp only [lift, bind_ok] at h
      obtain ⟨i11, hi11, h⟩ := (Frontend.bind_ok_iff _ _ _).mp h
      have fin := Result.ok_injective h
      simp only [decide_eq_true_eq] at fin
      have e5 := lenv i5 hi5
      have e8 := offv i8 hi8
      have sub := UScalar.sub_equiv (UScalar.cast .U64 (alloc.vec.Vec.len m.strings)) i5
      rw [hi11] at sub
      have cast := cast_len_val' m.strings
      have le' : i5.val ≤ (UScalar.cast .U64 (alloc.vec.Vec.len m.strings)).val := le
      have fin' : i8.val ≤ i11.val := fin
      have s1 := sub.2.1
      omega
    · have h2 : false = true := Result.ok_injective h
      cases h2
  · right
    rcases test_split h with ⟨k1, h⟩ | ⟨-, h⟩
    · exact .inl ⟨_, atomName_of "append" (by first | rfl | decide +kernel) k1, by simp, h⟩
    rcases test_split h with ⟨k1, h⟩ | ⟨-, h⟩
    · exact .inl ⟨_, atomName_of "private_append" (by first | rfl | decide +kernel) k1, by simp, h⟩
    rcases test_split h with ⟨k1, h⟩ | ⟨-, h⟩
    · exact .inl ⟨_, atomName_of "utf8" (by first | rfl | decide +kernel) k1, by simp, h⟩
    rcases test_split h with ⟨k1, h⟩ | ⟨-, h⟩
    · exact .inl ⟨_, atomName_of "utf16" (by first | rfl | decide +kernel) k1, by simp, h⟩
    rcases test_split h with ⟨k1, h⟩ | ⟨-, h⟩
    · exact .inl ⟨_, atomName_of "utf32" (by first | rfl | decide +kernel) k1, by simp, h⟩
    right
    rcases test_split h with ⟨k1, h⟩ | ⟨-, h⟩
    · obtain ⟨v, z⟩ := and_true h
      exact ⟨_, atomName_of "integer" (by first | rfl | decide +kernel) k1, by simp, v, z⟩
    rcases test_split h with ⟨k1, h⟩ | ⟨-, h⟩
    · obtain ⟨v, z⟩ := and_true h
      exact ⟨_, atomName_of "binary" (by first | rfl | decide +kernel) k1, by simp, v, z⟩
    rcases test_split h with ⟨k1, h⟩ | ⟨-, h⟩
    · obtain ⟨v, z⟩ := and_true h
      exact ⟨_, atomName_of "float" (by first | rfl | decide +kernel) k1, by simp, v, z⟩
    · have h2 : false = true := Result.ok_injective h
      cases h2

/-! ### `S5` `bs_match`: one command -/

/-- The shape of the command at `c[k]` that `match_command_width` gave a nonzero width. -/
private inductive CmdShape (m : BeamModule) (c : List BeamArg) (k : Nat) : Nat → Prop
  | ensureLeast {cmd u1 u2} (g0 : c[k]? = some cmd) (n : atomName m cmd = some "ensure_at_least")
      (g1 : c[k + 1]? = some (.Unsigned u1)) (g2 : c[k + 2]? = some (.Unsigned u2)) :
      CmdShape m c k 3
  | ensureExactly {cmd u1} (g0 : c[k]? = some cmd) (n : atomName m cmd = some "ensure_exactly")
      (g1 : c[k + 1]? = some (.Unsigned u1)) : CmdShape m c k 2
  | get {cmd nm u1 a2 a3 u4 a5} (g0 : c[k]? = some cmd) (n : atomName m cmd = some nm)
      (isGet : nm = "integer" ∨ nm = "binary")
      (g1 : c[k + 1]? = some (.Unsigned u1)) (g2 : c[k + 2]? = some a2)
      (f2 : beam.validate.flags_ok m a2 = ok true) (g3 : c[k + 3]? = some a3)
      (s3 : beam.validate.list_src_ok a3 = ok true) (g4 : c[k + 4]? = some (.Unsigned u4))
      (g5 : c[k + 5]? = some a5) (r5 : beam.validate.is_reg a5 = ok true) : CmdShape m c k 6
  | skip {cmd a1} (g0 : c[k]? = some cmd) (n : atomName m cmd = some "skip")
      (g1 : c[k + 1]? = some a1) (s1 : beam.validate.list_src_ok a1 = ok true) :
      CmdShape m c k 2
  | tail {cmd a1 a2 a3} (g0 : c[k]? = some cmd) (n : atomName m cmd = some "get_tail")
      (g1 : c[k + 1]? = some a1) (g2 : c[k + 2]? = some a2)
      (g3 : c[k + 3]? = some a3) (r3 : beam.validate.is_reg a3 = ok true) : CmdShape m c k 4
  | equal {cmd a1 wv vv} (g0 : c[k]? = some cmd) (n : atomName m cmd = some "=:=")
      (g1 : c[k + 1]? = some a1) (g2 : c[k + 2]? = some (.Unsigned wv))
      (g3 : c[k + 3]? = some (.Unsigned vv)) (le : wv.val ≤ 64) (lt : vv.val < 2 ^ wv.val) :
      CmdShape m c k 4

/-- Every element up to `k + n - 1` exists when `rest = len - k ≥ n`. -/
private theorem get_some {l : List BeamArg} {k j : Nat} (h : k + j < l.length) :
    ∃ a, l[k + j]? = some a := ⟨_, List.getElem?_eq_getElem h⟩

set_option maxHeartbeats 1600000 in
/-- What `match_command_width` checked of the command at `c[k]`, when it gave a nonzero width. -/
private theorem width_shape {m : BeamModule} {c : Slice BeamArg} {k w : Usize}
    (h : beam.validate.match_command_width m c k = ok w) (hw : w.val ≠ 0) :
    k.val + w.val ≤ c.val.length ∧ CmdShape m c.val k.val w.val := by
  have ne0 : (0#usize : Usize) ≠ w := fun e => hw (by rw [← e]; rfl)
  unfold beam.validate.match_command_width at h
  obtain ⟨rest, hrest, h⟩ := (Frontend.bind_ok_iff _ _ _).mp h
  have rv : rest.val = c.val.length - k.val ∧ k.val ≤ c.val.length := by
    have sub := UScalar.sub_equiv (Slice.len c) k
    rw [hrest] at sub
    have lv : (Slice.len c).val = c.val.length := by simp
    have s0 := sub.1
    have s1 := sub.2.1
    omega
  obtain ⟨cmd, g0, h⟩ := peel_at0 h
  rcases test_split h with ⟨n, h⟩ | ⟨-, h⟩
  · -- `ensure_at_least`
    have n' := atomName_of "ensure_at_least" (by first | rfl | decide +kernel) n
    split at h
    · rename_i ge
      have ge' : 3 ≤ rest.val := ge
      obtain ⟨a1, g1, hp⟩ := peel_at (by first | rfl | simp) h
      obtain ⟨tu1, h⟩ := test_true ne0 hp
      clear hp
      obtain ⟨u1, rfl⟩ : ∃ u, a1 = .Unsigned u := by
        cases a1 <;> first | exact ⟨_, rfl⟩ |
          (exfalso; have h2 : false = true := Result.ok_injective tu1; cases h2)
      obtain ⟨a2, g2, hp⟩ := peel_at (by first | rfl | simp) h
      obtain ⟨tu2, h⟩ := test_true ne0 hp
      clear hp
      obtain ⟨u2, rfl⟩ : ∃ u, a2 = .Unsigned u := by
        cases a2 <;> first | exact ⟨_, rfl⟩ |
          (exfalso; have h2 : false = true := Result.ok_injective tu2; cases h2)
      have hwv := Result.ok_injective h
      have wn : w.val = 3 := by rw [← hwv]; rfl
      refine ⟨by rw [wn]; omega, ?_⟩
      rw [wn]; exact .ensureLeast g0 n' g1 g2
    · exact absurd (Result.ok_injective h) ne0
  rcases test_split h with ⟨n, h⟩ | ⟨-, h⟩
  · -- `ensure_exactly`
    have n' := atomName_of "ensure_exactly" (by first | rfl | decide +kernel) n
    split at h
    · rename_i ge
      have ge' : 2 ≤ rest.val := ge
      obtain ⟨a1, g1, hp⟩ := peel_at (by first | rfl | simp) h
      obtain ⟨tu1, h⟩ := test_true ne0 hp
      clear hp
      obtain ⟨u1, rfl⟩ : ∃ u, a1 = .Unsigned u := by
        cases a1 <;> first | exact ⟨_, rfl⟩ |
          (exfalso; have h2 : false = true := Result.ok_injective tu1; cases h2)
      have hwv := Result.ok_injective h
      have wn : w.val = 2 := by rw [← hwv]; rfl
      refine ⟨by rw [wn]; omega, ?_⟩
      rw [wn]; exact .ensureExactly g0 n' g1
    · exact absurd (Result.ok_injective h) ne0
  rcases test_split h with ⟨n, h⟩ | ⟨-, h⟩
  · -- `integer`
    have n' := atomName_of "integer" (by first | rfl | decide +kernel) n
    split at h
    · rename_i ge
      have ge' : 6 ≤ rest.val := ge
      obtain ⟨a1, g1, hp⟩ := peel_at (by first | rfl | simp) h
      obtain ⟨tu1, h⟩ := test_true ne0 hp
      clear hp
      obtain ⟨u1, rfl⟩ : ∃ u, a1 = .Unsigned u := by
        cases a1 <;> first | exact ⟨_, rfl⟩ |
          (exfalso; have h2 : false = true := Result.ok_injective tu1; cases h2)
      obtain ⟨a2, g2, h⟩ := peel_at (by first | rfl | simp) h
      obtain ⟨f2, h⟩ := test_true ne0 h
      obtain ⟨a3, g3, h⟩ := peel_at (by first | rfl | simp) h
      obtain ⟨s3, h⟩ := test_true ne0 h
      obtain ⟨a4, g4, hp⟩ := peel_at (by first | rfl | simp) h
      obtain ⟨tu4, h⟩ := test_true ne0 hp
      clear hp
      obtain ⟨u4, rfl⟩ : ∃ u, a4 = .Unsigned u := by
        cases a4 <;> first | exact ⟨_, rfl⟩ |
          (exfalso; have h2 : false = true := Result.ok_injective tu4; cases h2)
      obtain ⟨a5, g5, h⟩ := peel_at (by first | rfl | simp) h
      obtain ⟨r5, h⟩ := test_true ne0 h
      have hwv := Result.ok_injective h
      have wn : w.val = 6 := by rw [← hwv]; rfl
      refine ⟨by rw [wn]; omega, ?_⟩
      rw [wn]; exact .get g0 n' (.inl rfl) g1 g2 f2 g3 s3 g4 g5 r5
    · exact absurd (Result.ok_injective h) ne0
  rcases test_split h with ⟨n, h⟩ | ⟨-, h⟩
  · -- `binary`
    have n' := atomName_of "binary" (by first | rfl | decide +kernel) n
    split at h
    · rename_i ge
      have ge' : 6 ≤ rest.val := ge
      obtain ⟨a1, g1, hp⟩ := peel_at (by first | rfl | simp) h
      obtain ⟨tu1, h⟩ := test_true ne0 hp
      clear hp
      obtain ⟨u1, rfl⟩ : ∃ u, a1 = .Unsigned u := by
        cases a1 <;> first | exact ⟨_, rfl⟩ |
          (exfalso; have h2 : false = true := Result.ok_injective tu1; cases h2)
      obtain ⟨a2, g2, h⟩ := peel_at (by first | rfl | simp) h
      obtain ⟨f2, h⟩ := test_true ne0 h
      obtain ⟨a3, g3, h⟩ := peel_at (by first | rfl | simp) h
      obtain ⟨s3, h⟩ := test_true ne0 h
      obtain ⟨a4, g4, hp⟩ := peel_at (by first | rfl | simp) h
      obtain ⟨tu4, h⟩ := test_true ne0 hp
      clear hp
      obtain ⟨u4, rfl⟩ : ∃ u, a4 = .Unsigned u := by
        cases a4 <;> first | exact ⟨_, rfl⟩ |
          (exfalso; have h2 : false = true := Result.ok_injective tu4; cases h2)
      obtain ⟨a5, g5, h⟩ := peel_at (by first | rfl | simp) h
      obtain ⟨r5, h⟩ := test_true ne0 h
      have hwv := Result.ok_injective h
      have wn : w.val = 6 := by rw [← hwv]; rfl
      refine ⟨by rw [wn]; omega, ?_⟩
      rw [wn]; exact .get g0 n' (.inr rfl) g1 g2 f2 g3 s3 g4 g5 r5
    · exact absurd (Result.ok_injective h) ne0
  rcases test_split h with ⟨n, h⟩ | ⟨-, h⟩
  · -- `skip`
    have n' := atomName_of "skip" (by first | rfl | decide +kernel) n
    split at h
    · rename_i ge
      have ge' : 2 ≤ rest.val := ge
      obtain ⟨a1, g1, h⟩ := peel_at (by first | rfl | simp) h
      obtain ⟨s1, h⟩ := test_true ne0 h
      have hwv := Result.ok_injective h
      have wn : w.val = 2 := by rw [← hwv]; rfl
      refine ⟨by rw [wn]; omega, ?_⟩
      rw [wn]; exact .skip g0 n' g1 s1
    · exact absurd (Result.ok_injective h) ne0
  rcases test_split h with ⟨n, h⟩ | ⟨-, h⟩
  · -- `get_tail`
    have n' := atomName_of "get_tail" (by first | rfl | decide +kernel) n
    split at h
    · rename_i ge
      have ge' : 4 ≤ rest.val := ge
      obtain ⟨a3, g3, h⟩ := peel_at (by first | rfl | simp) h
      obtain ⟨r3, h⟩ := test_true ne0 h
      have hwv := Result.ok_injective h
      obtain ⟨a1, g1⟩ := get_some (l := c.val) (k := k.val) (j := 1) (by omega)
      obtain ⟨a2, g2⟩ := get_some (l := c.val) (k := k.val) (j := 2) (by omega)
      have wn : w.val = 4 := by rw [← hwv]; rfl
      refine ⟨by rw [wn]; omega, ?_⟩
      rw [wn]; exact .tail g0 n' g1 g2 g3 r3
    · exact absurd (Result.ok_injective h) ne0
  rcases test_split h with ⟨n, h⟩ | ⟨-, h⟩
  · -- `=:=`
    have n' := atomName_of "=:=" (by first | rfl | decide +kernel) n
    split at h
    · rename_i ge
      have ge' : 4 ≤ rest.val := ge
      obtain ⟨a2, g2, h⟩ := peel_at (by first | rfl | simp) h
      obtain ⟨a3, g3, h⟩ := peel_at (by first | rfl | simp) h
      obtain ⟨eq, h⟩ := test_true ne0 h
      have hwv := Result.ok_injective h
      obtain ⟨wv, vv, rfl, rfl, le, lt⟩ := equal_true eq
      obtain ⟨a1, g1⟩ := get_some (l := c.val) (k := k.val) (j := 1) (by omega)
      have wn : w.val = 4 := by rw [← hwv]; rfl
      refine ⟨by rw [wn]; omega, ?_⟩
      rw [wn]; exact .equal g0 n' g1 g2 g3 le lt
    · exact absurd (Result.ok_injective h) ne0
  · exact absurd (Result.ok_injective h) ne0

/-! ### The reference lowering of a checked operand list -/

section Lowering

variable {ctx : Frontend.Context} {m : BeamModule} (hm : ctx.module = m)
  {items : List BeamArg}
  (src : ∀ a ∈ items, beam.validate.list_src_ok a = ok true → (ctx.src a).isSome)
  (reg : ∀ a ∈ items, beam.validate.is_reg a = ok true → (Frontend.register a).isSome)
  (fl : ∀ a ∈ items, beam.validate.flags_ok m a = ok true → (bitsFlags ctx a).isSome)

include hm src fl in
/-- Every segment `segments_ok` accepts from `s[k]` on lowers. -/
private theorem segments_lower {s : Slice BeamArg} (hs : s.val = items) :
    ∀ (f : Nat) (k : Usize), s.val.length - k.val = f →
      beam.validate.segments_ok_loop m s true k = ok true →
      (lowerBinSegments ctx (s.val.drop k.val)).isSome := by
  intro f
  induction f using Nat.strong_induction_on with
  | _ f ih =>
  intro k hf h
  have mem : ∀ {j a}, s.val[j]? = some a → a ∈ items := fun g => by
    rw [← hs]; exact List.mem_of_getElem? g
  rw [beam.validate.segments_ok_loop] at h
  by_cases lt : k < Slice.len s
  · simp only [lt, ↓reduceIte] at h
    rcases test_split h with ⟨seg, h⟩ | ⟨-, h⟩
    · obtain ⟨k1, hk1, h⟩ := (Frontend.bind_ok_iff _ _ _).mp h
      have k1v := BeamcProofs.Lift.AtomTable.add_val hk1
      have k1v' : k1.val = k.val + 6 := by rw [k1v]; rfl
      obtain ⟨a0, a1, a2, a3, a4, a5, g0, g1, g2, g3, g4, g5, n1, n2, f3, kind⟩ :=
        segment_facts seg
      have l5 := lt_of_get g5
      have tail := ih (s.val.length - k1.val) (by omega) k1 rfl h
      have drop6 : s.val.drop k.val = a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: s.val.drop k1.val := by
        rw [drop_cons_of g0, drop_cons_of g1, drop_cons_of g2, drop_cons_of g3, drop_cons_of g4,
          drop_cons_of g5, k1v']
      rw [drop6]
      obtain ⟨_, hseg1, _⟩ := nonneg_some n1
      obtain ⟨unit, hunit, _⟩ := nonneg_some n2
      obtain ⟨⟨tl, targs⟩, htl⟩ := Option.isSome_iff_exists.mp tail
      obtain ⟨⟨e, sg⟩, hfl⟩ := Option.isSome_iff_exists.mp (fl _ (mem g3) f3)
      rcases kind with ⟨hnm, off, len, hoff, hlen', bound⟩ | ⟨nm, hnm, inList, v⟩ |
          ⟨nm, hnm, inList, v, z⟩
      · have bound' : off + len ≤ ctx.module.strings.length := by rw [hm]; simpa using bound
        simp [lowerBinSegments, hseg1, hunit, hm, hnm, lowerBinSegment, hfl, hoff, hlen',
          stringBytes, bound, htl]
      · obtain ⟨sv, hsv⟩ := Option.isSome_iff_exists.mp (src _ (mem g4) v)
        simp only [List.mem_cons, List.not_mem_nil, or_false] at inList
        rcases inList with rfl | rfl | rfl | rfl | rfl <;>
          simp [lowerBinSegments, hseg1, hunit, hm, hnm, lowerBinSegment, hfl, hsv, htl]
      · obtain ⟨sv, hsv⟩ := Option.isSome_iff_exists.mp (src _ (mem g4) v)
        obtain ⟨sz, hsz⟩ := Option.isSome_iff_exists.mp (src _ (mem g5) z)
        simp only [List.mem_cons, List.not_mem_nil, or_false] at inList
        rcases inList with rfl | rfl | rfl <;>
          simp [lowerBinSegments, hseg1, hunit, hm, hnm, lowerBinSegment, hfl, hsv, hsz, htl]
    · -- the test failed: the loop stops with `false`
      rw [beam.validate.segments_ok_loop] at h
      simp at h
  · have ge : s.val.length ≤ k.val := by
      have : ¬ k.val < (Slice.len s).val := lt
      simpa using this
    simp [List.drop_eq_nil_of_le ge, lowerBinSegments]

include hm src reg fl in
/-- The commands `match_commands_ok` accepts from `c[k]` on parse, and each lowers. -/
private theorem commands_lower {c : Slice BeamArg} (hc : c.val = items) (fail : Option Nat) :
    ∀ (f : Nat) (k : Usize), c.val.length - k.val = f → k.val ≤ c.val.length →
      beam.validate.match_commands_ok_loop m c true k = ok true →
      ∃ cmds, matchCommands m (c.val.drop k.val) = some cmds ∧
        (cmds.mapM (lowerMatchCommand ctx fail)).isSome := by
  intro f
  induction f using Nat.strong_induction_on with
  | _ f ih =>
  intro k hf hk h
  have mem : ∀ {j a}, c.val[j]? = some a → a ∈ items := fun g => by
    rw [← hc]; exact List.mem_of_getElem? g
  rw [beam.validate.match_commands_ok_loop] at h
  by_cases lt : k < Slice.len c
  · simp only [lt, ↓reduceIte] at h
    obtain ⟨w, hw, h⟩ := (Frontend.bind_ok_iff _ _ _).mp h
    split at h
    · -- width 0: the loop stops with `false`
      rw [beam.validate.match_commands_ok_loop] at h
      simp at h
    · rename_i nz
      have nz' : w.val ≠ 0 := fun e => nz (UScalar.eq_of_val_eq (by simpa using e))
      obtain ⟨k1, hk1, h⟩ := (Frontend.bind_ok_iff _ _ _).mp h
      have k1v := BeamcProofs.Lift.AtomTable.add_val hk1
      obtain ⟨fits, shape⟩ := width_shape hw nz'
      generalize hn : w.val = n at shape
      obtain ⟨tl, htl, ltl⟩ := ih (c.val.length - k1.val) (by omega) k1 rfl (by omega) h
      rw [k1v] at htl
      obtain ⟨ys, hys⟩ := Option.isSome_iff_exists.mp ltl
      cases shape with
      | ensureLeast g0 n g1 g2 =>
        rw [drop_cons_of g0, drop_cons_of g1, drop_cons_of g2]
        rw [matchCommands]
        all_goals first
          | exact n
          | (rw [show k.val + 2 + 1 = k.val + w.val by omega, htl]
             simp only [Option.map_some, Option.some.injEq, exists_eq_left']
             simp [List.mapM_cons, lowerMatchCommand, hys])
      | ensureExactly g0 n g1 =>
        rw [drop_cons_of g0, drop_cons_of g1]
        rw [matchCommands]
        all_goals first
          | exact n
          | (rw [show k.val + 1 + 1 = k.val + w.val by omega, htl]
             simp only [Option.map_some, Option.some.injEq, exists_eq_left']
             simp [List.mapM_cons, lowerMatchCommand, hys])
      | get g0 n isGet g1 g2 f2 g3 s3 g4 g5 r5 =>
        rw [drop_cons_of g0, drop_cons_of g1, drop_cons_of g2, drop_cons_of g3, drop_cons_of g4,
          drop_cons_of g5]
        obtain ⟨⟨e, sg⟩, hfl⟩ := Option.isSome_iff_exists.mp (fl _ (mem g2) f2)
        obtain ⟨sv, hsv⟩ := Option.isSome_iff_exists.mp (src _ (mem g3) s3)
        obtain ⟨rv, hrv⟩ := Option.isSome_iff_exists.mp (reg _ (mem g5) r5)
        rcases isGet with rfl | rfl
        all_goals
          rw [matchCommands.eq_def]
          simp only [n]
          all_goals first
            | exact n
            | (rw [show k.val + 5 + 1 = k.val + w.val by omega, htl]
               simp only [Option.map_some, Option.some.injEq, exists_eq_left']
               simp [List.mapM_cons, lowerMatchCommand, hys, hfl, hsv, hrv])
      | skip g0 n g1 s1 =>
        rw [drop_cons_of g0, drop_cons_of g1]
        obtain ⟨sv, hsv⟩ := Option.isSome_iff_exists.mp (src _ (mem g1) s1)
        rw [matchCommands]
        all_goals first
          | exact n
          | (rw [show k.val + 1 + 1 = k.val + w.val by omega, htl]
             simp only [Option.map_some, Option.some.injEq, exists_eq_left']
             simp [List.mapM_cons, lowerMatchCommand, hys, hsv])
      | tail g0 n g1 g2 g3 r3 =>
        rw [drop_cons_of g0, drop_cons_of g1, drop_cons_of g2, drop_cons_of g3]
        obtain ⟨rv, hrv⟩ := Option.isSome_iff_exists.mp (reg _ (mem g3) r3)
        rw [matchCommands.eq_def]
        simp only [n]
        all_goals first
          | exact n
          | (rw [show k.val + 3 + 1 = k.val + w.val by omega, htl]
             simp only [Option.map_some, Option.some.injEq, exists_eq_left']
             simp [List.mapM_cons, lowerMatchCommand, hys, hrv])
      | equal g0 n g1 g2 g3 le lt =>
        rw [drop_cons_of g0, drop_cons_of g1, drop_cons_of g2, drop_cons_of g3]
        rw [matchCommands.eq_def]
        simp only [n]
        all_goals first
          | exact n
          | exact ⟨le, lt⟩
          | (rw [show k.val + 3 + 1 = k.val + w.val by omega, htl]
             simp only [le, lt, and_self, ↓reduceIte, Option.map_some, Option.some.injEq, exists_eq_left']
             simp [List.mapM_cons, lowerMatchCommand, hys])
  · have ge : c.val.length ≤ k.val := by
      have : ¬ k.val < (Slice.len c).val := lt
      simpa using this
    refine ⟨[], ?_, by simp⟩
    rw [List.drop_eq_nil_of_le ge, matchCommands]

end Lowering

/-! ### The table entries -/

private theorem lookupOp' (op : U32) (index : Usize) (info : beam.opcodes.OpInfo)
    (nonzero : op ≠ 0#u32) (supported : ¬op > beam.opcodes.MAX_GENERIC_OPCODE)
    (cast : UScalar.cast .Usize op = index)
    (read : Array.index_usize beam.opcodes.OPCODES index = ok info) :
    beam.opcodes.op_info op = ok (some info) := by
  rw [beam.opcodes.op_info, ite_eq_right nonzero, ite_eq_right supported, cast]
  change Aeneas.Std.bind (ok index) _ = _
  rw [bind_ok, read, bind_ok]

set_option maxRecDepth 4096 in
theorem opInfo_177 : beam.opcodes.op_info 177#u32 = ok (some
    { «name» := toStr "bs_create_bin", arity := 6#u8, spec := toStr "LMUUDl",
      obsolete := false }) := by
  apply lookupOp' _ 177#usize
  · scalar_tac
  · rw [beam.opcodes.MAX_GENERIC_OPCODE]; scalar_tac
  · apply UScalar.eq_of_val_eq; simp
  · unfold beam.opcodes.OPCODES; rfl

set_option maxRecDepth 4096 in
theorem opInfo_182 : beam.opcodes.op_info 182#u32 = ok (some
    { «name» := toStr "bs_match", arity := 3#u8, spec := toStr "LSl", obsolete := false }) := by
  apply lookupOp' _ 182#usize
  · scalar_tac
  · rw [beam.opcodes.MAX_GENERIC_OPCODE]; scalar_tac
  · apply UScalar.eq_of_val_eq; simp
  · unfold beam.opcodes.OPCODES; rfl

theorem spec_LMUUDl : (toStr "LMUUDl").val = [76#u8, 77#u8, 85#u8, 85#u8, 68#u8, 108#u8] := by
  first | rfl | decide +kernel
theorem spec_LSl : (toStr "LSl").val = [76#u8, 83#u8, 108#u8] := by
  first | rfl | decide +kernel

private theorem len6 {α} {l : List α} (h : l.length = 6) :
    ∃ a b c e f g, l = [a, b, c, e, f, g] := by
  match l, h with
  | [a, b, c, e, f, g], _ => exact ⟨a, b, c, e, f, g, rfl⟩

/-- The items of every operand list `check_args_ranges` accepted are in range. -/
private theorem list_items_in_range {m : BeamModule} {defined : Slice Bool}
    {args : Slice BeamArg} {depth : U32} {r : Unit}
    (h : beam.validate.check_args_ranges m defined args depth = ok (.Ok r)) :
    ∀ items, BeamArg.List items ∈ args.val → ∀ a ∈ items.val, ArgInRange m defined a := by
  unfold beam.validate.check_args_ranges at h
  obtain ⟨err, run, h⟩ := (Frontend.bind_tc_ok_iff _ _ _).mp h
  cases err with
  | some ce => simp at h
  | none =>
    intro items member
    obtain ⟨j, hj, found⟩ := List.getElem_of_mem member
    have accepted := Frontend.check_args_ranges_loop_none _ none 0#usize rfl run j hj (by simp)
    rw [found] at accepted
    exact Frontend.check_arg_ranges_list_items accepted

private theorem deref_val {α} (v : alloc.vec.Vec α) : (alloc.vec.Vec.deref v).val = v.val := by
  show (Slice.from v.val v.property).val = v.val
  rw [Slice.from_val]

/-! ### What `fragment_shape_ok` says of `bs_create_bin` and `bs_match` -/

theorem shape_create_bin {m : BeamModule} {ins : BeamInstr} {a0 a1 a2 a3 a4 : BeamArg}
    {items : alloc.vec.Vec BeamArg}
    (hop : ins.opcode.val = 177) (hargs : ins.args.val = [a0, a1, a2, a3, a4, .List items])
    (h : beam.validate.fragment_shape_ok m ins = ok true) :
    beam.validate.segments_ok m (alloc.vec.Vec.deref items) = ok true := by
  have e : ins.opcode = 177#u16 := UScalar.eq_of_val_eq hop
  unfold beam.validate.fragment_shape_ok at h
  simp (config := { decide := true }) only [e, beam.opcodes.OP_FMOVE, beam.opcodes.OP_FADD, beam.opcodes.OP_FSUB, beam.opcodes.OP_FMUL, beam.opcodes.OP_FDIV, beam.opcodes.OP_FNEGATE, beam.opcodes.OP_SET_TUPLE_ELEMENT, beam.opcodes.OP_GET_RECORD_FIELD, beam.opcodes.OP_BS_GET_FLOAT2, beam.opcodes.OP_BS_GET_UTF8, beam.opcodes.OP_BS_SKIP_UTF8, beam.opcodes.OP_BS_GET_UTF16, beam.opcodes.OP_BS_SKIP_UTF16, beam.opcodes.OP_BS_GET_UTF32, beam.opcodes.OP_BS_SKIP_UTF32, beam.opcodes.OP_BS_START_MATCH4, beam.opcodes.OP_BS_GET_INTEGER2, beam.opcodes.OP_BS_GET_BINARY2, beam.opcodes.OP_BS_SKIP_BITS2, beam.opcodes.OP_BS_CREATE_BIN, ↓reduceIte] at h
  rw [vidx hargs (i := 5#usize) (by simp), bind_ok] at h
  simp only [show (5#usize : Usize).val = 5 from rfl, List.getElem_cons_succ,
    List.getElem_cons_zero] at h
  exact h

theorem shape_bs_match {m : BeamModule} {ins : BeamInstr} {a0 a1 : BeamArg}
    {items : alloc.vec.Vec BeamArg}
    (hop : ins.opcode.val = 182) (hargs : ins.args.val = [a0, a1, .List items])
    (h : beam.validate.fragment_shape_ok m ins = ok true) :
    beam.validate.match_commands_ok m (alloc.vec.Vec.deref items) = ok true := by
  have e : ins.opcode = 182#u16 := UScalar.eq_of_val_eq hop
  unfold beam.validate.fragment_shape_ok at h
  simp (config := { decide := true }) only [e, beam.opcodes.OP_FMOVE, beam.opcodes.OP_FADD, beam.opcodes.OP_FSUB, beam.opcodes.OP_FMUL, beam.opcodes.OP_FDIV, beam.opcodes.OP_FNEGATE, beam.opcodes.OP_SET_TUPLE_ELEMENT, beam.opcodes.OP_GET_RECORD_FIELD, beam.opcodes.OP_BS_GET_FLOAT2, beam.opcodes.OP_BS_GET_UTF8, beam.opcodes.OP_BS_SKIP_UTF8, beam.opcodes.OP_BS_GET_UTF16, beam.opcodes.OP_BS_SKIP_UTF16, beam.opcodes.OP_BS_GET_UTF32, beam.opcodes.OP_BS_SKIP_UTF32, beam.opcodes.OP_BS_START_MATCH4, beam.opcodes.OP_BS_GET_INTEGER2, beam.opcodes.OP_BS_GET_BINARY2, beam.opcodes.OP_BS_SKIP_BITS2, beam.opcodes.OP_BS_CREATE_BIN, beam.opcodes.OP_BS_MATCH, ↓reduceIte] at h
  rw [vidx hargs (i := 2#usize) (by simp), bind_ok] at h
  simp only [show (2#usize : Usize).val = 2 from rfl, List.getElem_cons_succ,
    List.getElem_cons_zero] at h
  exact h

/-! ### `S4` and `S5` lower -/

/-- The facts about the items of an operand list of a validated instruction that the lowering of
segments and commands uses. -/
private theorem item_facts {link : Frontend.Linkage} {m d : BeamModule}
    {literals : List (Option FullVal)} {ctx : Frontend.Context} {dv : alloc.vec.Vec Bool}
    (hctx : Frontend.moduleContext link m literals = some ctx)
    (hatoms : m.atoms = d.atoms) (hlits : m.literals = d.literals)
    (atomsIn : ∀ a ∈ d.atoms.val, a ∈ link.names)
    (litLen : literals.length = d.literals.val.length) (litSome : ∀ x ∈ literals, x.isSome)
    (hvals : Frontend.literalValues link m.literals.val = ok literals)
    {items : List BeamArg} (inRange : ∀ a ∈ items, ArgInRange d (alloc.vec.Vec.deref dv) a) :
    (∀ a ∈ items, beam.validate.list_src_ok a = ok true → (ctx.src a).isSome) ∧
    (∀ a ∈ items, beam.validate.is_reg a = ok true → (Frontend.register a).isSome) ∧
    (∀ a ∈ items, beam.validate.flags_ok m a = ok true → (bitsFlags ctx a).isSome) := by
  refine ⟨fun a am h => ?_, fun a am h => ?_, fun a _ h => flags_some hctx hvals litSome h⟩
  · rcases list_src_true h with s | ⟨v, rfl, lt⟩
    · exact srcOk_of hctx hatoms hlits atomsIn litLen litSome s (inRange a am)
    · have lt' : v.val < 9223372036854775808 := lt
      simp [Frontend.Context.src, Frontend.source, Frontend.register, Frontend.immediate, lt']
  · obtain ⟨n, hn⟩ := reg_some' (is_reg_true h) (inRange a am)
    simp [hn]

set_option maxHeartbeats 1600000 in
theorem createBin_lowers {link : Frontend.Linkage} {m d : BeamModule}
    {literals : List (Option FullVal)} {ctx : Frontend.Context} {pc : Nat} {ins : BeamInstr}
    {dv : alloc.vec.Vec Bool}
    (hctx : Frontend.moduleContext link m literals = some ctx)
    (hcode : m.code = d.code) (hatoms : m.atoms = d.atoms) (hlits : m.literals = d.literals)
    (hl : beam.validate.check_labels d = ok (.Ok dv))
    (arity : ∀ ins ∈ d.code.val, ∃ oi, beam.opcodes.op_info (UScalar.cast .U32 ins.opcode) =
      ok (some oi) ∧ ins.args.val.length = oi.arity.val)
    (atomsIn : ∀ a ∈ d.atoms.val, a ∈ link.names)
    (litLen : literals.length = d.literals.val.length) (litSome : ∀ x ∈ literals, x.isSome)
    (hvals : Frontend.literalValues link m.literals.val = ok literals)
    (hops : beam.validate.check_instr_operands d (alloc.vec.Vec.deref dv) ins = ok (.Ok ()))
    (hshape : beam.validate.fragment_shape_ok m ins = ok true)
    (mem : ins.opcode.val ∈ Fragment.createBinOps) :
    (LiftGuard.lowerSource ctx pc ins).isSome := by
  apply lowerSource_of_lowerInstruction
  obtain ⟨_, hm, _, _⟩ := context_eq hctx
  obtain ⟨⟨r, hr⟩, _⟩ := check_instr_operands_parts hops
  have rng : ∀ a ∈ ins.args.val, ArgInRange d (alloc.vec.Vec.deref dv) a := by
    intro a am; exact check_args_ranges_all hr a (by simpa using am)
  have listRng := list_items_in_range hr
  obtain ⟨oi, hoi, len, kinds⟩ := check_instr_operands_facts hops
  have kinds' : Kinds d ins oi.spec := by
    intro j hj
    obtain ⟨ha, k⟩ := kinds j hj
    exact ⟨by simpa using ha, by simpa using k⟩
  simp only [Fragment.createBinOps, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases ins with ⟨opcode, args⟩
  simp only at *
  have op := mem
  cases entry_of (ins := ⟨opcode, args⟩) hoi (X := 177#u32) (by rw [op]; rfl) opInfo_177
  obtain ⟨a0, a1, a2, a3, a4, a5, hargs⟩ := len6 (by simpa using len)
  obtain ⟨l, rfl⟩ := kind_label (kindAt spec_LMUUDl kinds' 0 (by simp) _ rfl a0 (by simp [hargs]))
  obtain ⟨u2, rfl⟩ := kind_unsigned (kindAt spec_LMUUDl kinds' 2 (by simp) _ rfl a2 (by simp [hargs]))
  obtain ⟨u3, rfl⟩ := kind_unsigned (kindAt spec_LMUUDl kinds' 3 (by simp) _ rfl a3 (by simp [hargs]))
  have d4 := kind_dest (kindAt spec_LMUUDl kinds' 4 (by simp) _ rfl a4 (by simp [hargs]))
  obtain ⟨items, rfl⟩ := kind_list (kindAt spec_LMUUDl kinds' 5 (by simp) _ rfl a5 (by simp [hargs]))
  have seg := shape_create_bin (ins := ⟨opcode, args⟩) op hargs hshape
  have inRange : ∀ a ∈ items.val, ArgInRange d (alloc.vec.Vec.deref dv) a :=
    listRng items (by rw [deref_val, hargs]; simp)
  obtain ⟨srcL, -, flL⟩ := item_facts hctx hatoms hlits atomsIn litLen litSome hvals inRange
  rw [hargs] at rng
  obtain ⟨n4, hn4⟩ := reg_some' d4 (rng a4 (by simp))
  obtain ⟨ft, hft⟩ := Option.isSome_iff_exists.mp
    (failTarget_some hctx hcode hl arity (rng (.Label l) (by simp)))
  unfold beam.validate.segments_ok at seg
  obtain ⟨i1, -, seg⟩ := (Frontend.bind_ok_iff _ _ _).mp seg
  split at seg
  · have h2 : false = true := Result.ok_injective seg
    cases h2
  have low := segments_lower hm srcL flL (s := alloc.vec.Vec.deref items) (deref_val items) _
    0#usize rfl seg
  rw [deref_val] at low
  simp only [show (0#usize : Usize).val = 0 from rfl, List.drop_zero] at low
  obtain ⟨⟨segs, sargs⟩, hsegs⟩ := Option.isSome_iff_exists.mp low
  simp [Frontend.lowerInstruction, op, hargs, lowerSingle, lowerComparison, lowerBits,
    lowerStructured, lowerFloat, lowerBitsExtra, hn4, hft, hsegs]

set_option maxHeartbeats 1600000 in
theorem bsMatch_lowers {link : Frontend.Linkage} {m d : BeamModule}
    {literals : List (Option FullVal)} {ctx : Frontend.Context} {pc : Nat} {ins : BeamInstr}
    {dv : alloc.vec.Vec Bool}
    (hctx : Frontend.moduleContext link m literals = some ctx)
    (hcode : m.code = d.code) (hatoms : m.atoms = d.atoms) (hlits : m.literals = d.literals)
    (hl : beam.validate.check_labels d = ok (.Ok dv))
    (arity : ∀ ins ∈ d.code.val, ∃ oi, beam.opcodes.op_info (UScalar.cast .U32 ins.opcode) =
      ok (some oi) ∧ ins.args.val.length = oi.arity.val)
    (atomsIn : ∀ a ∈ d.atoms.val, a ∈ link.names)
    (litLen : literals.length = d.literals.val.length) (litSome : ∀ x ∈ literals, x.isSome)
    (hvals : Frontend.literalValues link m.literals.val = ok literals)
    (hops : beam.validate.check_instr_operands d (alloc.vec.Vec.deref dv) ins = ok (.Ok ()))
    (hshape : beam.validate.fragment_shape_ok m ins = ok true)
    (mem : ins.opcode.val ∈ Fragment.bsMatchOps) :
    (LiftGuard.lowerSource ctx pc ins).isSome := by
  apply lowerSource_of_lowerInstruction
  obtain ⟨_, hm, _, _⟩ := context_eq hctx
  obtain ⟨⟨r, hr⟩, _⟩ := check_instr_operands_parts hops
  have rng : ∀ a ∈ ins.args.val, ArgInRange d (alloc.vec.Vec.deref dv) a := by
    intro a am; exact check_args_ranges_all hr a (by simpa using am)
  have listRng := list_items_in_range hr
  obtain ⟨oi, hoi, len, kinds⟩ := check_instr_operands_facts hops
  have kinds' : Kinds d ins oi.spec := by
    intro j hj
    obtain ⟨ha, k⟩ := kinds j hj
    exact ⟨by simpa using ha, by simpa using k⟩
  have src := fun {a : BeamArg} (s : IsSource a) (am : a ∈ ins.args.val) =>
    srcOk_of hctx hatoms hlits atomsIn litLen litSome s (rng a am)
  simp only [Fragment.bsMatchOps, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases ins with ⟨opcode, args⟩
  simp only at *
  have op := mem
  cases entry_of (ins := ⟨opcode, args⟩) hoi (X := 182#u32) (by rw [op]; rfl) opInfo_182
  obtain ⟨a0, a1, a2, hargs⟩ := len3 (by simpa using len)
  obtain ⟨l, rfl⟩ := kind_label (kindAt spec_LSl kinds' 0 (by simp) _ rfl a0 (by simp [hargs]))
  have s1 := kind_source (kindAt spec_LSl kinds' 1 (by simp) _ rfl a1 (by simp [hargs]))
  obtain ⟨items, rfl⟩ := kind_list (kindAt spec_LSl kinds' 2 (by simp) _ rfl a2 (by simp [hargs]))
  have cmds := shape_bs_match (ins := ⟨opcode, args⟩) op hargs hshape
  have inRange : ∀ a ∈ items.val, ArgInRange d (alloc.vec.Vec.deref dv) a :=
    listRng items (by rw [deref_val, hargs]; simp)
  obtain ⟨srcL, regL, flL⟩ := item_facts hctx hatoms hlits atomsIn litLen litSome hvals inRange
  rw [hargs] at rng src
  obtain ⟨v1, hv1⟩ := Option.isSome_iff_exists.mp (src s1 (by simp))
  obtain ⟨ft, hft⟩ := Option.isSome_iff_exists.mp
    (failTarget_some hctx hcode hl arity (rng (.Label l) (by simp)))
  obtain ⟨cs, hcs, low⟩ := commands_lower hm srcL regL flL (c := alloc.vec.Vec.deref items)
    (deref_val items) ft _ 0#usize rfl (by simp) cmds
  rw [deref_val] at hcs
  simp only [show (0#usize : Usize).val = 0 from rfl, List.drop_zero] at hcs
  obtain ⟨ys, hys⟩ := Option.isSome_iff_exists.mp low
  simp [Frontend.lowerInstruction, op, hargs, hft, hv1, hm, hcs, hys]

/-! ### A decoded module -/

/-- **The third batch's groups lower** in a module `decode_module` returns (premises as
`batch2_of_decoded`). -/
theorem batch3_of_decoded {bytes : Slice U8} {d m : BeamModule} {link : Frontend.Linkage}
    {literals : List (Option FullVal)} (h : beam.decode_module bytes = ok (.Ok d))
    (hcode : m.code = d.code) (hatoms : m.atoms = d.atoms) (hlits : m.literals = d.literals)
    (atomsIn : ∀ a ∈ d.atoms.val, a ∈ link.names)
    (litLen : literals.length = d.literals.val.length) (litSome : ∀ x ∈ literals, x.isSome)
    (hvals : Frontend.literalValues link m.literals.val = ok literals)
    (shaped : Frontend.FragmentCheck.ShapedAll m) :
    Fragment.GroupLowers link m literals Fragment.createBinOps ∧
    Fragment.GroupLowers link m literals Fragment.bsMatchOps := by
  obtain ⟨dv, hl, ops⟩ := decode_module_operands h
  have arity := fun ins mem => check_instr_operands_arity (ops ins mem)
  have facts : ∀ (index : Nat) (ins : BeamInstr), m.code.val[index]? = some ins →
      beam.validate.check_instr_operands d (alloc.vec.Vec.deref dv) ins = ok (.Ok ()) ∧
        beam.validate.fragment_shape_ok m ins = ok true := by
    intro index ins hins
    have mem : ins ∈ d.code.val := by rw [← hcode]; exact List.mem_of_getElem? hins
    exact ⟨ops ins mem, shaped index ins hins⟩
  refine ⟨?_, ?_⟩
  · intro ctx hctx index ins hins op pc _
    obtain ⟨hops, hshape⟩ := facts index ins hins
    exact createBin_lowers hctx hcode hatoms hlits hl arity atomsIn litLen litSome hvals hops
      hshape op
  · intro ctx hctx index ins hins op pc _
    obtain ⟨hops, hshape⟩ := facts index ins hins
    exact bsMatch_lowers hctx hcode hatoms hlits hl arity atomsIn litLen litSome hvals hops
      hshape op

end BeamcProofs.Top.Loader
