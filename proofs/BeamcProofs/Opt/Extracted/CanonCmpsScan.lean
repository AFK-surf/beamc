import BeamcProofs.Opt.Extracted.SpecretLayout
import BeamcProofs.Opt.Extracted.Dce

namespace BeamcProofs.Opt.Extracted.CanonCmps

open Aeneas Aeneas.Std Result ControlFlow BeamcCore.Opt
open BeamcProofs.Ssa (add1_ok bind_eq_ok)
open Specret (Blocks Values open_row read_row)

inductive Complement : ssa.CmpOp → ssa.CmpOp → Prop where
  | ge : Complement .Ge .Lt
  | ne : Complement .Ne .Eq
  | neExact : Complement .NeExact .EqExact

/-- Only a two-operand comparison with a single matching destination and
no side exit can set the production hit flag. -/
inductive InstructionEdit (cond : ssa.ValId) (hit : Bool) : ssa.SsaInstr → ssa.SsaInstr → Bool → Prop where
  | keep (instr : ssa.SsaInstr) : InstructionEdit cond hit instr instr hit
  | invert {dsts args : Values} {old new : ssa.CmpOp} :
      Complement old new → dsts.val = [cond] → args.val.length = 2 →
      InstructionEdit cond hit (.Prim dsts (.Cmp old) args none) (.Prim dsts (.Cmp new) args none) true

private theorem cmp_edit {cond : ssa.ValId} {hit next : Bool} {dsts args : Values}
    {old new : ssa.CmpOp} {exit : Option ssa.BlockId}
    (run : (match exit with
      | none =>
        if dsts.len = 1#usize then do
          let dst ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ssa.ValId) dsts 0#usize
          let sameDst ← ssa.ValId.Insts.CoreCmpPartialEqValId.eq dst cond
          if sameDst then
            if args.len = 2#usize then do
              let pos ← match old with
                | .EqExact => ok none
                | .NeExact => ok (some ssa.CmpOp.EqExact)
                | .Eq => ok none
                | .Ne => ok (some ssa.CmpOp.Eq)
                | .Lt => ok none
                | .Ge => ok (some ssa.CmpOp.Lt)
              match pos with
              | none => ok (hit, old)
              | some k => ok (true, k)
            else ok (hit, old)
          else ok (hit, old)
        else ok (hit, old)
      | some _ => ok (hit, old)) = ok (next, new)) :
    InstructionEdit cond hit (.Prim dsts (.Cmp old) args exit) (.Prim dsts (.Cmp new) args exit) next := by
  cases exit with
  | some _ => cases Result.ok_injective run; exact .keep _
  | none =>
    dsimp only at run
    split at run
    · rename_i one
      obtain ⟨dst, read, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨flag, compared, run⟩ := (bind_eq_ok _ _ _).mp run
      cases flag with
      | false => cases Result.ok_injective run; exact .keep _
      | true =>
        change (if args.len = 2#usize then _ else ok (hit, old)) = _ at run
        split at run
        · rename_i two
          have same : dst = cond := by
            simpa [ssa.ValId.Insts.CoreCmpPartialEqValId.eq] using compared
          have first := read_row read
          have len : dsts.val.length = 1 := by
            simpa using congrArg UScalar.val one
          have destinations : dsts.val = [cond] := by
            cases vals : dsts.val with
            | nil => simp [vals] at len
            | cons head tail =>
              have empty : tail = [] := by simpa [vals] using len
              have headEq : head = cond := by simpa [vals, same] using first
              simp [empty, headEq]
          have operands : args.val.length = 2 := by
            simpa using congrArg UScalar.val two
          cases old <;> simp only [bind_ok] at run <;> cases Result.ok_injective run
          all_goals first | exact .keep _ | exact .invert .ge destinations operands |
            exact .invert .ne destinations operands | exact .invert .neExact destinations operands
        · cases Result.ok_injective run; exact .keep _
    · cases Result.ok_injective run; exact .keep _

private theorem one_instruction {rows next : Blocks} {b i j : Usize} {cond : ssa.ValId} {hit hit' : Bool}
    (run : opt.fold.canon_cmps_loop0_loop0.body b cond rows i hit = ok (.cont (next, j, hit'))) :
    j.val = i.val + 1 ∧
      ∃ (row : ssa.SsaBlock) (old new : ssa.SsaInstr), rows.val[b.val]? = some row ∧ row.instrs.val[i.val]? = some old ∧
        InstructionEdit cond hit old new hit' ∧
        next = rows.set b { row with instrs := row.instrs.set i new } := by
  simp only [opt.fold.canon_cmps_loop0_loop0.body] at run
  obtain ⟨row, read, run⟩ := (bind_eq_ok _ _ _).mp run
  split at run
  · obtain ⟨⟨row', put⟩, opened, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨atRow, rfl⟩ := open_row opened
    have eq := Option.some.inj (atRow.symm.trans (read_row read))
    subst row'
    obtain ⟨⟨old, write⟩, atOld, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨readOld, rfl⟩ := open_row atOld
    obtain ⟨⟨found, new⟩, changed, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, inc, run⟩ := (bind_eq_ok _ _ _).mp run
    cases Result.ok_injective run
    refine ⟨add1_ok _ _ inc, row, old, new, read_row read, readOld, ?_, rfl⟩
    cases old
    all_goals try solve | cases Result.ok_injective changed; exact .keep _
    case Prim dsts op args exit =>
      cases op
      all_goals try solve | simp only [bind_ok] at changed; cases Result.ok_injective changed; exact .keep _
      case Cmp comparison =>
        obtain ⟨⟨flag, op, failure⟩, found, changed⟩ := (bind_eq_ok _ _ _).mp changed
        change (do
          let (flag', cmp) ← (_ : Result (Bool × ssa.CmpOp))
          ok (flag', ssa.PrimOp.Cmp cmp, exit)) = ok (flag, op, failure) at found
        obtain ⟨⟨flag', cmp⟩, selected, found⟩ := (bind_eq_ok _ _ _).mp found
        cases Result.ok_injective found
        cases Result.ok_injective changed
        exact cmp_edit selected
  · cases Result.ok_injective run

inductive Scan (b : Usize) (cond : ssa.ValId) (old : Blocks) : Blocks → Bool → Prop where
  | start : Scan b cond old old false
  | append {before after hit hit' i row oldInstr newInstr} :
      Scan b cond old before hit → before.val[b.val]? = some row →
      row.instrs.val[i.val]? = some oldInstr → InstructionEdit cond hit oldInstr newInstr hit' →
      after = before.set b { row with instrs := row.instrs.set i newInstr } →
      Scan b cond old after hit'

theorem scan {before after : Blocks} {b : Usize} {cond : ssa.ValId} {hit : Bool}
    (run : opt.fold.canon_cmps_loop0_loop0 before b cond 0#usize false = ok (after, hit)) :
    Scan b cond before after hit := by
  unfold opt.fold.canon_cmps_loop0_loop0 at run
  refine loop_partial _ (fun (rows, _, hit) => Scan b cond before rows hit)
    (fun (rows, hit) => Scan b cond before rows hit) ?_ _ (.start : Scan b cond before before false) _ run
  rintro ⟨rows, i, hit⟩ prior
  constructor
  · rintro ⟨result, found⟩ stop
    simp only [opt.fold.canon_cmps_loop0_loop0.body] at stop
    obtain ⟨_, _, stop⟩ := (bind_eq_ok _ _ _).mp stop
    split at stop
    · simp [bind_eq_ok] at stop
    · cases Result.ok_injective stop; exact prior
  · rintro ⟨result, j, found⟩ step
    obtain ⟨_, row, old, new, atRow, atInstr, edited, changed⟩ := one_instruction step
    exact .append prior atRow atInstr edited changed

private theorem set_same {α : Type} {v : alloc.vec.Vec α} {i : Usize} {x : α}
    (atIndex : v.val[i.val]? = some x) : v.set i x = v := by
  obtain ⟨inside, read⟩ := List.getElem?_eq_some_iff.mp atIndex
  apply alloc.vec.Vec.ext
  rw [alloc.vec.Vec.set_val_eq, ← read, List.set_getElem_self inside]

theorem Scan.no_hit {b : Usize} {cond : ssa.ValId} {before after : Blocks}
    (history : Scan b cond before after false) : after = before := by
  generalize equation : false = hit at history
  induction history with
  | start => rfl
  | append _ read indexed edited installed prior =>
    subst_vars
    cases edited with
    | keep =>
      rw [set_same indexed]
      exact (set_same read).trans (prior rfl)

/-- If all initial rows are free of boxed comparisons, the extracted
inner loop must keep the entire vector and leave the hit flag clear. -/
def NoBoxedCmp (rows : Blocks) : Prop :=
  ∀ row ∈ rows.val, ∀ dsts op args exit, (.Prim dsts (.Cmp op) args exit : ssa.SsaInstr) ∉ row.instrs.val

theorem Scan.no_comparisons {b : Usize} {cond : ssa.ValId} {before after : Blocks} {hit : Bool}
    (history : Scan b cond before after hit) (clean : NoBoxedCmp before) : after = before ∧ hit = false := by
  induction history with
  | start => exact ⟨rfl, rfl⟩
  | append _ read indexed edited installed prior =>
    obtain ⟨rfl, clear⟩ := prior
    cases edited with
    | invert =>
      exact False.elim (clean _ (List.mem_of_getElem? read) _ _ _ _ (List.mem_of_getElem? indexed))
    | keep =>
      rw [installed, set_same indexed, set_same read]
      exact ⟨rfl, clear⟩

end BeamcProofs.Opt.Extracted.CanonCmps
