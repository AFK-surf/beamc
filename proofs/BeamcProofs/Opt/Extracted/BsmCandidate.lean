import BeamcProofs.Opt.Extracted.SpecretLayout
import BeamcProofs.Opt.Extracted.Bsm

namespace BeamcProofs.Opt.Extracted.Bsm

open Aeneas Aeneas.Std Result ControlFlow BeamcCore.Opt
open BeamcProofs.Ssa (add1_ok bind_eq_ok sidx_ok)

private theorem slice_at {α : Type} {s : Slice α} {i : Usize} {x : α}
    (read : Slice.index_usize s i = ok x) : s.val[i.val]? = some x := by
  obtain ⟨inside, rfl⟩ := sidx_ok _ _ _ read
  exact List.getElem?_eq_getElem inside

def StartShape (instr : ssa.SsaInstr) : Prop :=
  ∃ dsts args fail, instr = .Prim dsts .BsStartMatch args (some fail) ∧
    dsts.val.length = 1 ∧ args.val.length = 1

def HeaderPrefix (instr : ssa.SsaInstr) : Prop :=
  (∃ cost, instr = .RedsCheck cost) ∨ (∃ line, instr = .Line line)

theorem is_start_shape {instr : ssa.SsaInstr}
    (read : opt.bsm.is_start instr = ok true) : StartShape instr := by
  obtain ⟨dsts, args, fail, shape, oneDst, oneArg⟩ := is_start_sound read
  exact ⟨dsts, args, fail, shape, congrArg UScalar.val oneDst, congrArg UScalar.val oneArg⟩

def HeaderStart (rows : Slice ssa.SsaInstr) (position : Usize) : Prop :=
  (∃ instr, rows.val[position.val]? = some instr ∧ StartShape instr) ∧
  ∀ i instr, i < position.val → rows.val[i]? = some instr → HeaderPrefix instr

theorem header_start_shape {rows : Slice ssa.SsaInstr} {position : Usize}
    (run : opt.bsm.header_start rows = ok (some position)) : HeaderStart rows position := by
  unfold opt.bsm.header_start at run
  obtain ⟨⟨found, valid⟩, scan, run⟩ := (bind_eq_ok _ _ _).mp run
  change (if (found != core.num.Usize.MAX) = true then
    if valid = true then ok (some found) else ok none else ok none) = ok (some position) at run
  split at run
  swap
  · cases Result.ok_injective run
  rename_i foundHere
  cases valid <;> simp only [Bool.false_eq_true, ↓reduceIte] at run
  · cases Result.ok_injective run
  · cases Option.some.inj (Result.ok_injective run)
    have present : position ≠ core.num.Usize.MAX := by simpa using foundHere
    let checked (k : Nat) := ∀ i instr, i < k → rows.val[i]? = some instr → HeaderPrefix instr
    unfold opt.bsm.header_start_loop at scan
    refine loop_partial _ (fun (k, selected, flag) => flag = true →
        if selected = core.num.Usize.MAX then checked k.val else HeaderStart rows selected)
      (fun (selected, flag) => flag = true → selected ≠ core.num.Usize.MAX → HeaderStart rows selected)
      ?_ _ (by simp [checked]) _ scan rfl present
    rintro ⟨k, idx, flag⟩ prior
    constructor
    · rintro ⟨out, okay⟩ step good nonmax
      simp only [opt.bsm.header_start_loop.body] at step
      split at step
      · split at step
        · simp [bind_eq_ok] at step
        · cases Result.ok_injective step
          simpa only [ite_eq_right nonmax] using prior good
      · cases Result.ok_injective step
        simpa only [ite_eq_right nonmax] using prior good
    · rintro ⟨next, out, okay⟩ step good
      simp only [opt.bsm.header_start_loop.body] at step
      split at step
      · rename_i inside
        split at step
        · rename_i sentinel
          obtain ⟨instr, read, step⟩ := (bind_eq_ok _ _ _).mp step
          obtain ⟨isStart, test, step⟩ := (bind_eq_ok _ _ _).mp step
          obtain ⟨⟨_, _⟩, pair, step⟩ := (bind_eq_ok _ _ _).mp step
          obtain ⟨_, inc, step⟩ := (bind_eq_ok _ _ _).mp step
          cases Result.ok_injective step
          cases isStart <;> simp only [Bool.false_eq_true, ↓reduceIte] at pair
          · obtain ⟨canSkip, skip, pair⟩ := (bind_eq_ok _ _ _).mp pair
            cases Result.ok_injective pair
            have flags := Bool.and_eq_true_iff.mp good
            rw [ite_eq_left sentinel]
            intro i row earlier atRow
            by_cases old : i < k.val
            · have was := prior flags.1
              rw [ite_eq_left sentinel] at was
              exact was i row old atRow
            · have same : i = k.val := by have := add1_ok _ _ inc; omega
              subst i
              cases Option.some.inj ((slice_at read).symm.trans atRow)
              exact can_precede_start_sound (flags.2 ▸ skip)
          · cases Result.ok_injective pair
            have notMax : k ≠ core.num.Usize.MAX := by
              intro equal
              have bound := rows.property
              change k.val < rows.val.length at inside
              rw [equal] at inside
              simp [core.num.Usize.MAX] at inside
              omega
            rw [ite_eq_right notMax]
            refine ⟨⟨instr, slice_at read, is_start_shape test⟩, ?_⟩
            simpa only [sentinel, ↓reduceIte] using prior good
        · cases Result.ok_injective step
      · cases Result.ok_injective step

/-- A successful lookup names the last occurrence of the value. -/
theorem last_parameter_shape {params : Slice ssa.ValId} {value : ssa.ValId} {position : Usize}
    (run : opt.bsm.last_parameter params value = ok position) (present : position ≠ core.num.Usize.MAX) :
    params.val[position.val]? = some value ∧
      ∀ i, position.val < i → params.val[i]? ≠ some value := by
  let last (n : Nat) (idx : Usize) := idx ≠ core.num.Usize.MAX →
    params.val[idx.val]? = some value ∧ ∀ i, idx.val < i → i < n → params.val[i]? ≠ some value
  unfold opt.bsm.last_parameter opt.bsm.last_parameter_loop at run
  refine loop_partial _ (fun (k, idx) => last k.val idx)
    (fun idx => idx ≠ core.num.Usize.MAX → params.val[idx.val]? = some value ∧
      ∀ i, idx.val < i → params.val[i]? ≠ some value) ?_ _ (by simp [last]) _ run present
  rintro ⟨k, idx⟩ prior
  constructor
  · intro out step nonmax
    simp only [opt.bsm.last_parameter_loop.body] at step
    split at step
    · simp [bind_eq_ok] at step
    · rename_i outside
      cases Result.ok_injective step
      obtain ⟨found, greatest⟩ := prior nonmax
      refine ⟨found, fun i newer read => ?_⟩
      have inside := (List.getElem?_eq_some_iff.mp read).1
      have endOf : params.val.length ≤ k.val := by simpa using outside
      exact greatest i newer (lt_of_lt_of_le inside endOf) read
  · rintro ⟨next, out⟩ step
    simp only [opt.bsm.last_parameter_loop.body,
      ssa.ValId.Insts.CoreCmpPartialEqValId.eq, bind_ok] at step
    split at step
    · obtain ⟨x, read, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, assigned, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, inc, step⟩ := (bind_eq_ok _ _ _).mp step
      cases Result.ok_injective step
      split at assigned
      · rename_i same
        cases Result.ok_injective assigned
        intro _
        refine ⟨(of_decide_eq_true same : x = value) ▸ slice_at read, ?_⟩
        intro i larger inside
        have := add1_ok _ _ inc
        omega
      · rename_i different
        cases Result.ok_injective assigned
        intro nonmax
        obtain ⟨found, greatest⟩ := prior nonmax
        refine ⟨found, fun i newer within atValue => ?_⟩
        by_cases priorIndex : i < k.val
        · exact greatest i newer priorIndex atValue
        · have same : i = k.val := by have := add1_ok _ _ inc; omega
          subst i
          exact different (decide_eq_true (Option.some.inj ((slice_at read).symm.trans atValue)))
    · cases Result.ok_injective step

end BeamcProofs.Opt.Extracted.Bsm
