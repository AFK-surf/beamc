import BeamcCore.Lift.Funs
import BeamcProofs.Opt.EscapeLoop
import BeamcProofs.Ssa.VerifyCommon
import BeamcProofs.Sim.BeamToSsa.LiftCloseFields

/-! The lifter's `select_val` table keys (`switch_key`, `switch_cases`): a key of table shape
classifies, and on table keys every case classifies (`switch_cases_keys`). Moved from
`Top/LiftB0Select` so the F0 emitter (`LiftF0Emit`) can use it. -/

namespace BeamcProofs.Top.LiftB0Select

open Aeneas Aeneas.Std beamc_core BeamcCore.Opt Result
open BeamcProofs.Opt.Extracted
open BeamcProofs.Sim.BeamToSsa
open BeamcCore.Lift.ssa.lift (FnLift LiftInput)
open BeamcProofs.Ssa (bind_eq_ok)

/-- A case key the lifter's table takes (`switch_key` gives `some`; check_narrow's
`SwitchKeysOk`): an atom, a small integer literal, or an unsigned integer below `2 ^ 59`. -/
def SwitchKeyShape : beam.BeamArg → Prop
  | .Atom _ => True
  | .LiteralInt x => BeamcCore.Lift.ssa.program.small_fits x = ok true
  | .Unsigned n => n.val < 2 ^ 59
  | _ => False

/-- Every key of a select case list has a table shape (the keys sit at the even positions of the
list; a trailing unpaired entry is ignored, as by the lifter and the decoder). -/
def SwitchKeys (entries : List beam.BeamArg) : Prop :=
  ∀ (m : Nat) (a : beam.BeamArg), m % 2 = 0 → m + 1 < entries.length → entries[m]? = some a →
    SwitchKeyShape a

/-- The lifter's table key for a key argument: an atom through the module's atom map, or a small
unsigned integer. -/
def KeyRow (input : LiftInput) (keyArg : beam.BeamArg) (key : ssa.SwitchKey) : Prop :=
  (∃ i g : U32, keyArg = .Atom i ∧ input.mc.atom_map.val[i.val]? = some g ∧ key = .Atom g) ∨
    (∃ x : I64, keyArg = .LiteralInt x ∧ key = .Small x) ∨
    (∃ n : U64, keyArg = .Unsigned n ∧ n.val < 2 ^ 59 ∧ key = .Small (UScalar.hcast .I64 n))

/-- Case `j` of the lifter's table: the `j`-th key/label pair, the key as `KeyRow`, the label
resolved by `FnLift.target`. -/
def CaseRow (state : FnLift) (input : LiftInput) (entries : List beam.BeamArg) (index : Usize)
    (j : Nat) (c : ssa.SwitchCase) : Prop :=
  ∃ (keyArg : beam.BeamArg) (label : U32) (labelArg : beam.BeamArg),
    entries[2 * j]? = some keyArg ∧ KeyRow input keyArg c.key ∧
    entries[2 * j + 1]? = some labelArg ∧ BeamcCore.Lift.ssa.lift.label_of labelArg = ok label ∧
    FnLift.target state input label index = ok (.Ok (c.target, c.args))

/-- `1 << 59` as the lifter computes it. -/
theorem shift59 : (1#u64 <<< 59#i32 : Result U64) = ok 576460752303423488#u64 := by rfl

/-- `switch_key` on a table key gives its `KeyRow` key. -/
theorem switch_key_row {input : LiftInput} {keyArg : beam.BeamArg} {key : Option ssa.SwitchKey}
    (ok' : SwitchKeyShape keyArg)
    (run : FnLift.switch_key (alloc.vec.Vec.deref input.mc.atom_map) keyArg = ok key) :
    ∃ k, key = some k ∧ KeyRow input keyArg k := by
  cases keyArg with
  | Atom i =>
    simp only [FnLift.switch_key, lift, bind_ok] at run
    obtain ⟨i2, mapped, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain rfl := (Result.ok_injective run).symm
    obtain ⟨inside, mappedVal⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ mapped
    refine ⟨_, rfl, .inl ⟨i, i2, rfl, ?_, rfl⟩⟩
    rw [List.getElem?_eq_getElem (by simpa [BeamcProofs.Ssa.deref_val, BeamcProofs.Ssa.cast_usize] using inside)]
    simpa [BeamcProofs.Ssa.deref_val, BeamcProofs.Ssa.cast_usize] using mappedVal.symm
  | LiteralInt x =>
    simp only [SwitchKeyShape] at ok'
    simp only [FnLift.switch_key, ok', bind_ok, ite_true] at run
    obtain rfl := (Result.ok_injective run).symm
    exact ⟨_, rfl, .inr (.inl ⟨x, rfl, rfl⟩)⟩
  | Unsigned n =>
    simp only [SwitchKeyShape] at ok'
    simp only [FnLift.switch_key, shift59, bind_ok] at run
    split at run
    · simp only [lift, bind_ok] at run
      obtain rfl := (Result.ok_injective run).symm
      exact ⟨_, rfl, .inr (.inr ⟨n, rfl, ok', rfl⟩)⟩
    · rename_i big
      exfalso
      apply big
      show n.val < (576460752303423488#u64 : U64).val
      have : (576460752303423488#u64 : U64).val = 2 ^ 59 := by decide
      omega
  | _ => simp [SwitchKeyShape] at ok'

set_option maxHeartbeats 800000 in
/-- **`switch_cases` on table keys.** Every key classifies (`allKeys`), and the table has one case
per key/label pair, in order. -/
theorem switch_cases_keys {state : FnLift} {input : LiftInput} {entries : Slice beam.BeamArg}
    {index : Usize} {cases : alloc.vec.Vec ssa.SwitchCase} {allKeys : Bool}
    (keys : SwitchKeys entries.val)
    (run : FnLift.switch_cases state input entries index = ok (.Ok (cases, allKeys))) :
    allKeys = true ∧ cases.val.length = entries.val.length / 2 ∧
      ∀ j c, cases.val[j]? = some c → CaseRow state input entries.val index j c := by
  unfold FnLift.switch_cases at run
  obtain ⟨half, _, run⟩ := (bind_eq_ok _ _ _).mp run
  unfold FnLift.switch_cases_loop at run
  simp only at run
  let Inv (cur : alloc.vec.Vec ssa.SwitchCase × Bool × Usize) : Prop :=
    cur.2.1 = true ∧ cur.2.2.val % 2 = 0 ∧ cur.2.2.val ≤ entries.val.length ∧
      cur.1.val.length = cur.2.2.val / 2 ∧
      ∀ j c, cur.1.val[j]? = some c → CaseRow state input entries.val index j c
  let Post (out : core.result.Result (alloc.vec.Vec ssa.SwitchCase × Bool) beamc_core.CompileError) : Prop :=
    ∀ cs b, out = .Ok (cs, b) → b = true ∧ cs.val.length = entries.val.length / 2 ∧
      ∀ j c, cs.val[j]? = some c → CaseRow state input entries.val index j c
  have lenVal : (Slice.len entries).val = entries.val.length := Slice.len_val entries
  refine BeamcProofs.Opt.Escape.loop_success _ Inv Post ?_ ?_
    (alloc.vec.Vec.with_capacity ssa.SwitchCase half, true, 0#usize) _
    ⟨rfl, by simp, by simp, by simp [alloc.vec.Vec.with_capacity], fun j c h => by
      simp [alloc.vec.Vec.with_capacity] at h⟩ run cases allKeys rfl
  · rintro ⟨cur, okKeys, k⟩ ⟨next, okNext, k'⟩ ⟨okTrue, parity, bound, size, rows⟩ step
    simp only at okTrue parity bound size rows
    subst okTrue
    simp only [FnLift.switch_cases_loop.body] at step
    obtain ⟨k1, add1, step⟩ := (bind_eq_ok _ _ _).mp step
    have k1Val : k1.val = k.val + 1 := by
      have := UScalar.add_equiv k 1#usize
      rw [add1] at this
      simpa using this.2.1
    split at step
    · rename_i inside
      have inside' : k.val + 1 < entries.val.length := by
        have : k1.val < (Slice.len entries).val := inside
        omega
      obtain ⟨keyArg, keyAt, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨key, keyRun, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨labelArg, labelAt, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨label, labelled, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨status, resolved, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, keyVal⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ keyAt
      obtain ⟨_, labelVal⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ labelAt
      have keyFound : entries.val[k.val]? = some keyArg := by
        rw [List.getElem?_eq_getElem (by omega), keyVal]
      have labelFound : entries.val[k.val + 1]? = some labelArg := by
        rw [← k1Val, List.getElem?_eq_getElem (by omega), labelVal]
      obtain ⟨kk, rfl, keyRow⟩ := switch_key_row (keys k.val keyArg parity inside' keyFound) keyRun
      cases status with
      | Err err =>
        simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at step
      | Ok edge =>
        obtain ⟨target, args⟩ := edge
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at step
        obtain ⟨pair, matchRun, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨pushed, push, matchRun⟩ := (bind_eq_ok _ _ _).mp matchRun
        obtain rfl := (Result.ok_injective matchRun).symm
        obtain ⟨k2, add2, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨rfl, rfl, rfl⟩ : pushed = next ∧ true = okNext ∧ k2 = k' := by
          have := ControlFlow.cont.inj (Result.ok_injective step)
          simp only [Prod.mk.injEq] at this
          exact ⟨this.1, this.2.1, this.2.2⟩
        have k2Val : k2.val = k.val + 2 := by
          have := UScalar.add_equiv k 2#usize
          rw [add2] at this
          simpa using this.2.1
        have pushedVal := BeamcProofs.Ssa.push_ok _ _ _ push
        refine ⟨rfl, (show k2.val % 2 = 0 by omega), (show k2.val ≤ entries.val.length by omega),
          (show pushed.val.length = k2.val / 2 by rw [pushedVal, List.length_append, size]; simp; omega), ?_⟩
        show ∀ j c, pushed.val[j]? = some c → CaseRow state input entries.val index j c
        intro j c found
        rw [pushedVal] at found
        by_cases old : j < cur.val.length
        · rw [List.getElem?_append_left old] at found
          exact rows j c found
        · have jEq : j = cur.val.length := by
            have := (List.getElem?_eq_some_iff.mp found).1
            simp at this
            omega
          subst jEq
          rw [List.getElem?_append_right (le_refl _), Nat.sub_self] at found
          obtain rfl := Option.some.inj found.symm
          have twice : 2 * cur.val.length = k.val := by omega
          refine ⟨keyArg, label, labelArg, by rw [twice]; exact keyFound, keyRow,
            by rw [twice]; exact labelFound, labelled, ?_⟩
          exact resolved
    · cases Result.ok_injective step
  · rintro ⟨cur, okKeys, k⟩ out ⟨okTrue, parity, bound, size, rows⟩ step
    simp only at okTrue parity bound size rows
    simp only [FnLift.switch_cases_loop.body] at step
    obtain ⟨k1, add1, step⟩ := (bind_eq_ok _ _ _).mp step
    have k1Val : k1.val = k.val + 1 := by
      have := UScalar.add_equiv k 1#usize
      rw [add1] at this
      simpa using this.2.1
    split at step
    · obtain ⟨keyArg, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨key, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨labelArg, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨label, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨status, _, step⟩ := (bind_eq_ok _ _ _).mp step
      cases status with
      | Err err =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at step
        obtain ⟨r, residual, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain rfl := (ControlFlow.done.inj (Result.ok_injective step)).symm
        obtain ⟨e, rfl⟩ := LiftCloseFields.residual_err residual
        intro cs b h
        cases h
      | Ok edge =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at step
        split at step <;>
        · obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
          obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
          cases Result.ok_injective step
    · rename_i past
      obtain rfl := (ControlFlow.done.inj (Result.ok_injective step)).symm
      intro cs b h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (core.result.Result.Ok.inj h)
      refine ⟨okTrue, ?_, rows⟩
      have : ¬ k1.val < entries.val.length := by
        intro h'; exact past (by rw [← lenVal] at h'; exact h')
      omega

end BeamcProofs.Top.LiftB0Select
