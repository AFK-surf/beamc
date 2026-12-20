/-
The literal tables of a decoded module are accepted by the extracted ETF decoder: the production
`decode_module` (`crates/beamc-core/src/beam/mod.rs:1191`) ends with `validate_module`, whose last
check `check_literals` (`crates/beamc-core/src/beam/validate.rs:527`) runs the same extracted
`beam.etf.decode_etf` that `Frontend.literalValues` uses on every `LitT` entry. Consumed by
`Top.CompileSpec.literals_decode` (formerly obligation `DECODE-LIT`).
-/
import BeamcProofs.Frontend.DecodeValues

namespace BeamcProofs.Frontend

open Aeneas Aeneas.Std Result beamc_core beam

theorem bind_ok_iff {α β} (x : Result α) (g : α → Result β) (y : β) :
    Std.bind x g = ok y ↔ ∃ a, x = ok a ∧ g a = ok y := by
  cases x with
  | ret a => simp
  | vis e k => simp
  | div => simp

theorem bind_tc_ok_iff {α β} (x : Result α) (g : α → Result β) (y : β) :
    (x >>= g) = ok y ↔ ∃ a, x = ok a ∧ g a = ok y :=
  bind_ok_iff x g y

theorem add_one_val {i next : Usize} (advance : i + 1#usize = ok next) :
    next.val = i.val + 1 := by
  have arithmetic := UScalar.add_equiv i 1#usize
  rw [advance] at arithmetic
  simpa using arithmetic.2.1

theorem branch_continue_iff {T E} (r : core.result.Result T E) (v : T) :
    core.result.Result.Insts.CoreOpsTry.branch r = ok (.Continue v) ↔ r = .Ok v := by
  cases r <;> simp [core.result.Result.Insts.CoreOpsTry.branch]

theorem from_residual_ne_ok {T E F} (inst : core.convert.From F E)
    (r : core.result.Result Never E) (x : T) :
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual T inst r ≠
      ok (.Ok x) := by
  intro h
  cases r with
  | Ok n => cases n
  | Err e =>
    simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
    obtain ⟨_, _, h⟩ := (bind_ok_iff _ _ _).mp h
    simp at h

/-- `validate_module` accepts a module only after `check_literals` and then `check_prologue`
accepted it: its last two steps (`crates/beamc-core/src/beam/validate.rs`, `validate_module`). -/
theorem validate_module_tail {m : BeamModule}
    (h : beam.validate.validate_module m = ok (.Ok ())) :
    beam.validate.check_literals m = ok (.Ok ()) ∧ beam.validate.check_prologue m = ok (.Ok ()) := by
  unfold beam.validate.validate_module at h
  obtain ⟨r, _, h⟩ := (bind_tc_ok_iff _ _ _).mp h
  obtain ⟨cf, hcf, h⟩ := (bind_tc_ok_iff _ _ _).mp h
  cases r with
  | Err e =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf
    cases Result.ok_injective hcf
    exact absurd h (from_residual_ne_ok _ _ _)
  | Ok code =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf
    cases Result.ok_injective hcf
    obtain ⟨r, _, h⟩ := (bind_tc_ok_iff _ _ _).mp h
    obtain ⟨cf, hcf, h⟩ := (bind_tc_ok_iff _ _ _).mp h
    cases r with
    | Err e =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf
      cases Result.ok_injective hcf
      exact absurd h (from_residual_ne_ok _ _ _)
    | Ok _ =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf
      cases Result.ok_injective hcf
      obtain ⟨r, _, h⟩ := (bind_tc_ok_iff _ _ _).mp h
      obtain ⟨cf, hcf, h⟩ := (bind_tc_ok_iff _ _ _).mp h
      cases r with
      | Err e =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf
        cases Result.ok_injective hcf
        exact absurd h (from_residual_ne_ok _ _ _)
      | Ok _ =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf
        cases Result.ok_injective hcf
        obtain ⟨r, _, h⟩ := (bind_tc_ok_iff _ _ _).mp h
        obtain ⟨cf, hcf, h⟩ := (bind_tc_ok_iff _ _ _).mp h
        cases r with
        | Err e =>
          simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf
          cases Result.ok_injective hcf
          exact absurd h (from_residual_ne_ok _ _ _)
        | Ok _ =>
          simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf
          cases Result.ok_injective hcf
          obtain ⟨r, hr, h⟩ := (bind_tc_ok_iff _ _ _).mp h
          obtain ⟨cf, hcf, h⟩ := (bind_tc_ok_iff _ _ _).mp h
          cases r with
          | Err e =>
            simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf
            cases Result.ok_injective hcf
            exact absurd h (from_residual_ne_ok _ _ _)
          | Ok u =>
            simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf
            cases Result.ok_injective hcf
            cases u
            exact ⟨hr, h⟩

/-- `validate_module` accepts a module only after `check_literals` accepted it. -/
theorem validate_module_literals {m : BeamModule}
    (h : beam.validate.validate_module m = ok (.Ok ())) :
    beam.validate.check_literals m = ok (.Ok ()) :=
  (validate_module_tail h).1

/-- `validate_module` accepts a module only after `check_prologue` accepted it (the module
prologue: only `label` / `line` before the first `func_info`). -/
theorem validate_module_prologue {m : BeamModule}
    (h : beam.validate.validate_module m = ok (.Ok ())) :
    beam.validate.check_prologue m = ok (.Ok ()) :=
  (validate_module_tail h).2

/-- `decode_module` returns a module only after `validate_module` accepted that same module
(`crates/beamc-core/src/beam/mod.rs`, `decode_module`: `decode_module_raw`, then
`validate_module`). -/
theorem decode_module_validated {bytes : Slice U8} {m : BeamModule}
    (h : beam.decode_module bytes = ok (.Ok m)) :
    beam.validate.validate_module m = ok (.Ok ()) := by
  unfold beam.decode_module at h
  obtain ⟨r, _, h⟩ := (bind_tc_ok_iff _ _ _).mp h
  obtain ⟨cf, hcf, h⟩ := (bind_tc_ok_iff _ _ _).mp h
  cases r with
  | Err e =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf
    cases Result.ok_injective hcf
    exact absurd h (from_residual_ne_ok _ _ _)
  | Ok raw =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf
    cases Result.ok_injective hcf
    obtain ⟨r, hv, h⟩ := (bind_tc_ok_iff _ _ _).mp h
    obtain ⟨cf, hcf, h⟩ := (bind_tc_ok_iff _ _ _).mp h
    cases r with
    | Err e =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf
      cases Result.ok_injective hcf
      exact absurd h (from_residual_ne_ok _ _ _)
    | Ok u =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf
      cases Result.ok_injective hcf
      cases core.result.Result.Ok.inj (Result.ok_injective h)
      exact hv

theorem deref_eq_slice {α} (v : alloc.vec.Vec α) : v.deref = v.slice := by
  apply Slice.ext
  show (Slice.from v.val v.property).val = v.slice.val
  rw [Slice.from_val]
  rfl

/-- `check_literals_loop` ends without an error only if every `LitT` entry from `t` on is
decoded by `decode_etf` without error. -/
theorem check_literals_loop_none {m : BeamModule} :
    ∀ (n : Nat) (err : Option CompileError) (t : Usize), m.literals.val.length - t.val = n →
      beam.validate.check_literals_loop m err t = ok none →
      ∀ i (hi : i < m.literals.val.length), t.val ≤ i →
        ∃ term, etf.decode_etf m.literals.val[i].slice = ok (.Ok term) := by
  intro n
  induction n with
  | zero => intro err t hn _ i hi ht; omega
  | succ n ih =>
    intro err t hn h i hi ht
    have hlt : t < alloc.vec.Vec.len m.literals := by
      show t.val < (alloc.vec.Vec.len m.literals).val
      rw [alloc.vec.Vec.len_val]; simp only [alloc.vec.Vec.length]; omega
    rw [beam.validate.check_literals_loop] at h
    simp only [hlt, ↓reduceIte, alloc.vec.Vec.index_slice_index] at h
    obtain ⟨v, hv, h⟩ := (bind_ok_iff _ _ _).mp h
    have hv' : v = m.literals.val[t.val] := by
      have inBounds : t.val < m.literals.val.length := by omega
      simp only [alloc.vec.Vec.index_usize, alloc.vec.Vec.getElem?_Nat_eq,
        List.getElem?_eq_getElem inBounds] at hv
      exact (Result.ok_injective hv).symm
    obtain ⟨r, hr, h⟩ := (bind_ok_iff _ _ _).mp h
    cases r with
    | Err ce =>
      simp only at h
      rw [beam.validate.check_literals_loop] at h
      simp at h
    | Ok term =>
      simp only at h
      obtain ⟨t1, ht1, h⟩ := (bind_ok_iff _ _ _).mp h
      have next := add_one_val ht1
      rcases Nat.eq_or_lt_of_le ht with same | later
      · subst same
        subst hv'
        exact ⟨term, deref_eq_slice _ ▸ hr⟩
      · exact ih err t1 (by omega) h i hi (by omega)

/-- `check_literals` succeeds only if every `LitT` entry decodes. -/
theorem check_literals_ok {m : BeamModule}
    (h : beam.validate.check_literals m = ok (.Ok ())) :
    ∀ entry ∈ m.literals.val, ∃ term, etf.decode_etf entry.slice = ok (.Ok term) := by
  unfold beam.validate.check_literals at h
  obtain ⟨err, run, h⟩ := (bind_ok_iff _ _ _).mp h
  cases err with
  | some ce => simp at h
  | none =>
    intro entry member
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem member
    exact check_literals_loop_none _ none 0#usize rfl run i hi (by simp)

/-- `literalValues` returns `ok` on any table whose entries `decode_etf` does not fail on. -/
theorem literalValues_ok (link : Linkage) :
    ∀ entries : List (alloc.vec.Vec U8),
      (∀ entry ∈ entries, ∃ term, etf.decode_etf entry.slice = ok (.Ok term)) →
      ∃ values, literalValues link entries = ok values
  | [], _ => ⟨[], rfl⟩
  | entry :: rest, decodes => by
    obtain ⟨term, decoded⟩ := decodes entry List.mem_cons_self
    obtain ⟨tail, restOk⟩ := literalValues_ok link rest
      (fun e member => decodes e (List.mem_cons_of_mem _ member))
    exact ⟨etfValue link term term.nodes.length term.root.val :: tail,
      by simp [literalValues, decoded, restOk]⟩

/-- **`DECODE-LIT` discharged**: the `LitT` table of every module `decode_module` returns is
accepted by `literalValues` (no decoder failure). -/
theorem decode_module_literalValues (link : Linkage) {bytes : Slice U8} {m : BeamModule}
    (h : beam.decode_module bytes = ok (.Ok m)) :
    ∃ values, literalValues link m.literals.val = ok values :=
  literalValues_ok link _ (check_literals_ok (validate_module_literals (decode_module_validated h)))

end BeamcProofs.Frontend
