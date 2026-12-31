import BeamcCore.LowerRt.Funs
import BeamcProofs.Opt.Extracted.Dce
import BeamcProofs.Opt.Nothrow.Csr

namespace BeamcProofs.Sim.SsaToMach.CycleReductions

open Aeneas Aeneas.Std Result ControlFlow BeamcCore.Opt
open BeamcProofs.Ssa (bind_eq_ok vidx_ok push_ok add1_ok cast_usize)
open BeamcProofs.Opt.Extracted (loop_partial)
open BeamcCore.Opt.NothrowProofs (cast_val)

private abbrev U32Vec := alloc.vec.Vec U32

def positiveCheck : ssa.SsaInstr → Bool
  | .RedsCheck cost => decide (0 < cost.val)
  | _ => false

/-- A side exit is charged only by a positive check strictly before it. The
terminator has exit index equal to the instruction count. -/
def ChargedBefore (rows : List ssa.SsaInstr) (exit : Nat) : Prop :=
  ∃ i < exit, ∃ instr, rows[i]? = some instr ∧ positiveCheck instr = true

private abbrev noneFound : U32 := core.num.U32.MAX

private theorem noneFound_val : noneFound.val = U32.max := by
  unfold noneFound core.num.U32.MAX
  simp [U32.max, U32.rMax, U32.numBits]

theorem first_reds_check_spec {block : ssa.SsaBlock} {first : U32}
    (size : block.instrs.val.length ≤ U32.max)
    (run : BeamcCore.LowerRt.lower_rt.first_reds_check block = ok first) :
    ∀ exit ≤ block.instrs.val.length, first.val < exit ↔ ChargedBefore block.instrs.val exit := by
  let good (cursor : Nat) (found : U32) :=
    cursor ≤ block.instrs.val.length ∧ (found = noneFound ∨ found.val < cursor) ∧
    ∀ exit ≤ cursor, found.val < exit ↔ ChargedBefore block.instrs.val exit
  unfold BeamcCore.LowerRt.lower_rt.first_reds_check BeamcCore.LowerRt.lower_rt.first_reds_check_loop at run
  refine loop_partial _ (fun (cursor, found) => good cursor.val found)
    (fun result => ∀ exit ≤ block.instrs.val.length,
      result.val < exit ↔ ChargedBefore block.instrs.val exit) ?_ _ ?_ _ run
  · rintro ⟨cursor, found⟩ ⟨bounded, earliest, earlierCheck⟩
    constructor
    · intro out stopped
      simp only [BeamcCore.LowerRt.lower_rt.first_reds_check_loop.body] at stopped
      split at stopped
      · simp [bind_eq_ok] at stopped
      · rename_i atEnd
        change ¬ cursor.val < block.instrs.val.length at atEnd
        cases Result.ok_injective stopped
        have full : cursor.val = block.instrs.val.length := by omega
        simpa only [full] using earlierCheck
    · rintro ⟨next, selected⟩ step
      simp only [BeamcCore.LowerRt.lower_rt.first_reds_check_loop.body] at step
      split at step
      · rename_i more
        have inside : cursor.val < block.instrs.val.length := more
        obtain ⟨actual, choose, rest⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨advanced, increment, continued⟩ := (bind_eq_ok _ _ _).mp rest
        obtain ⟨sameIndex, sameResult⟩ := Prod.mk.inj (ControlFlow.cont.inj (Result.ok_injective continued))
        subst next
        subst selected
        have advance := add1_ok _ _ increment
        have existsEarlier {exit : Nat} (old : ChargedBefore block.instrs.val exit)
            (h : exit ≤ cursor.val + 1) :
            ChargedBefore block.instrs.val cursor.val ∨
              ∃ instr, block.instrs.val[cursor.val]? = some instr ∧ positiveCheck instr = true := by
          obtain ⟨i, before, instr, atIndex, positive⟩ := old
          by_cases earlier : i < cursor.val
          · exact Or.inl ⟨i, earlier, instr, atIndex, positive⟩
          · have same : i = cursor.val := by omega
            subst i
            exact Or.inr ⟨instr, atIndex, positive⟩
        by_cases unseen : found = noneFound
        · subst found
          obtain ⟨instr, read, chosen⟩ := (bind_eq_ok _ _ _).mp choose
          obtain ⟨bound, atIndex⟩ := vidx_ok _ _ _ read
          have fetched : block.instrs.val[cursor.val]? = some instr := by
            rw [List.getElem?_eq_getElem bound, ← atIndex]
          have selects : actual = if positiveCheck instr then UScalar.cast .U32 cursor else noneFound := by
            refine Result.ok_injective (chosen.symm.trans ?_)
            cases instr <;> try rfl
            rename_i charge
            have same : charge > 0#u32 ↔ 0 < charge.val := Iff.rfl
            simp only [positiveCheck, decide_eq_true_eq, same]
            split <;> rfl
          have cast : (UScalar.cast .U32 cursor).val = cursor.val :=
            cast_val .U32 cursor (by
              have bound : cursor.val ≤ U32.max := by omega
              simpa [U32.max, U32.numBits] using bound)
          have empty : ¬ ChargedBefore block.instrs.val cursor.val := by
            intro seen
            have crowded := (earlierCheck _ (Nat.le_refl _)).mpr seen
            rw [noneFound_val] at crowded
            omega
          by_cases charge : positiveCheck instr = true
          · rw [selects, ite_eq_left charge]
            refine ⟨by omega, Or.inr (by rw [cast]; omega), ?_⟩
            intro exit limit
            rw [cast]
            constructor
            · intro arrived
              exact ⟨cursor.val, arrived, instr, fetched, charge⟩
            · intro observed
              by_contra notEarlier
              exact empty (by
                obtain ⟨i, before, row, atRow, positive⟩ := observed
                exact ⟨i, by omega, row, atRow, positive⟩)
          · rw [selects, ite_eq_right charge]
            refine ⟨by omega, Or.inl rfl, ?_⟩
            intro exit limit
            rw [noneFound_val]
            constructor
            · omega
            · intro observed
              rcases existsEarlier observed (by omega) with earlier | ⟨row, found, positive⟩
              · exact (empty earlier).elim
              · rw [fetched] at found
                cases found
                exact (charge positive).elim
        · have same : actual = found := (Result.ok_injective (by simpa only [ite_eq_right unseen] using choose)).symm
          subst actual
          have earlier := earliest.resolve_left unseen
          refine ⟨by omega, Or.inr (by omega), ?_⟩
          intro exit limit
          by_cases before : exit ≤ cursor.val
          · exact earlierCheck exit before
          · have seen := (earlierCheck cursor.val (Nat.le_refl _)).mp earlier
            obtain ⟨i, atOld, row, fetched, counted⟩ := seen
            exact ⟨fun _ => ⟨i, by omega, row, fetched, counted⟩, fun _ => by omega⟩
      · cases Result.ok_injective step
  · refine ⟨by simp, Or.inl rfl, ?_⟩
    intro exit bound
    have zero : exit = 0 := by simpa using bound
    subst exit
    simp [ChargedBefore]

/-- A successful scan supplies both the exact first-check table and the bound
needed to read every exit position from the production u32 columns. -/
theorem first_check_table {f : ssa.SsaFunction} {first : U32Vec}
    (run : BeamcCore.LowerRt.lower_rt.checked_first_reds f = ok (.Ok first)) :
    first.val.length = f.blocks.val.length ∧
    (∀ block ∈ f.blocks.val, block.instrs.val.length ≤ U32.max) ∧
    ∀ (index : Nat) (block : ssa.SsaBlock) (check : U32),
      f.blocks.val[index]? = some block → first.val[index]? = some check →
      ∀ exit ≤ block.instrs.val.length, check.val < exit ↔ ChargedBefore block.instrs.val exit := by
  let rows (table : U32Vec) :=
    ∀ (index : Nat) (block : ssa.SsaBlock) (check : U32),
      f.blocks.val[index]? = some block → table.val[index]? = some check →
      block.instrs.val.length ≤ U32.max ∧
      ∀ exit ≤ block.instrs.val.length, check.val < exit ↔ ChargedBefore block.instrs.val exit
  have scanned : first.val.length = f.blocks.val.length ∧ rows first := by
    unfold BeamcCore.LowerRt.lower_rt.checked_first_reds
      BeamcCore.LowerRt.lower_rt.checked_first_reds_loop at run
    refine loop_partial _
      (fun (table, cursor) => table.val.length = cursor.val ∧ cursor.val ≤ f.blocks.val.length ∧ rows table)
      (fun out => ∀ table, out = .Ok table → table.val.length = f.blocks.val.length ∧ rows table) ?_ _
      ⟨by simp, by simp, by simp [rows, alloc.vec.Vec.new]⟩ _ run first rfl
    rintro ⟨table, cursor⟩ ⟨length, within, entries⟩
    constructor
    · intro output stopped answer successful
      subst output
      simp only [BeamcCore.LowerRt.lower_rt.checked_first_reds_loop.body] at stopped
      split at stopped
      · obtain ⟨block, _, rest⟩ := (bind_eq_ok _ _ _).mp stopped
        simp only [lift, bind_ok] at rest
        split at rest
        · obtain ⟨_, _, rejected⟩ := (bind_eq_ok _ _ _).mp rest
          cases ControlFlow.done.inj (Result.ok_injective rejected)
        · simp [bind_eq_ok] at rest
      · rename_i border
        change ¬ cursor.val < f.blocks.val.length at border
        cases core.result.Result.Ok.inj (ControlFlow.done.inj (Result.ok_injective stopped))
        exact ⟨by omega, entries⟩
    · rintro ⟨output, next⟩ advanced
      simp only [BeamcCore.LowerRt.lower_rt.checked_first_reds_loop.body] at advanced
      split at advanced
      · obtain ⟨block, read, rest⟩ := (bind_eq_ok _ _ _).mp advanced
        simp only [lift, bind_ok] at rest
        split at rest
        · obtain ⟨_, _, rejected⟩ := (bind_eq_ok _ _ _).mp rest
          cases Result.ok_injective rejected
        · rename_i bounded
          change ¬ (UScalar.cast .Usize core.num.U32.MAX).val < block.instrs.val.length at bounded
          rw [cast_usize, noneFound_val] at bounded
          have size : block.instrs.val.length ≤ U32.max := Nat.le_of_not_lt bounded
          obtain ⟨found, lookup, rest⟩ := (bind_eq_ok _ _ _).mp rest
          obtain ⟨added, push, rest⟩ := (bind_eq_ok _ _ _).mp rest
          obtain ⟨i, increment, continued⟩ := (bind_eq_ok _ _ _).mp rest
          obtain ⟨sameTable, sameIndex⟩ := Prod.mk.inj (ControlFlow.cont.inj (Result.ok_injective continued))
          subst output
          subst next
          obtain ⟨inside, actual⟩ := vidx_ok _ _ _ read
          have atRow : f.blocks.val[cursor.val]? = some block := by
            rw [List.getElem?_eq_getElem inside, ← actual]
          have step := add1_ok _ _ increment
          have appended := push_ok _ _ _ push
          refine ⟨by simp [appended, length, step], by omega, ?_⟩
          intro index b check atBlock inOutput
          have indexBound := (List.getElem?_eq_some_iff.mp inOutput).1
          rw [appended, List.length_append, length] at indexBound
          simp only [List.length_cons, List.length_nil] at indexBound
          by_cases old : index < cursor.val
          · rw [appended, List.getElem?_append_left (by omega)] at inOutput
            exact entries index b check atBlock inOutput
          · have same : index = cursor.val := by omega
            subst index
            rw [appended, List.getElem?_append_right (by omega), length, Nat.sub_self] at inOutput
            change some found = some check at inOutput
            cases Option.some.inj inOutput
            rw [atRow] at atBlock
            cases Option.some.inj atBlock
            exact ⟨size, first_reds_check_spec size lookup⟩
      · cases Result.ok_injective advanced

  refine ⟨scanned.1, ?_, fun i block check atBlock atCheck => (scanned.2 i block check atBlock atCheck).2⟩
  intro block present
  obtain ⟨i, found⟩ := List.mem_iff_getElem?.mp present
  have within : i < first.val.length := scanned.1.symm ▸ (List.getElem?_eq_some_iff.mp found).1
  exact (scanned.2 i block first.val[i] found (List.getElem?_eq_getElem within)).1

end BeamcProofs.Sim.SsaToMach.CycleReductions
