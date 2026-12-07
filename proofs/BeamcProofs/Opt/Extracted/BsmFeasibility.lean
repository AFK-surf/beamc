import BeamcProofs.Opt.Extracted.BsmContexts

namespace BeamcProofs.Opt.Extracted.Bsm

open Aeneas Aeneas.Std Result ControlFlow BeamcCore.Opt
open BeamcProofs.Ssa (add1_ok bind_eq_ok cast_usize)
open Specret (read_row)

def PlainPredecessor (f : ssa.SsaFunction) (header : Usize) (pred : U32) : Prop :=
  pred.val ≠ header.val ∧ ∃ row target args,
    f.blocks.val[pred.val]? = some row ∧ row.term = .Jump target args

def FeasibleIncoming (f : ssa.SsaFunction) (header p : Usize) (marks : Contexts) (es : Incoming) : Prop :=
  ∀ (i : Nat) pred arm, es.val[i]? = some (pred, arm) →
    ∃ v, opt.rewrite.edge_arg f pred arm p = ok (some v) ∧
      (IsContext marks v ∨ PlainPredecessor f header pred)

def NoSideExit (row : ssa.SsaBlock) (h : Usize) : Prop :=
  ∀ (i : Nat) instr target, row.instrs.val[i]? = some instr →
    opt.ir.instr_side_exit instr = ok (some target) → target.val ≠ h.val

private theorem no_side_exit_block {blocks : Specret.Blocks} {h b : Usize} {initial : Bool}
    {row : ssa.SsaBlock} (atRow : blocks.val[b.val]? = some row)
    (run : opt.bsm.hoist_one_loop1_loop0 blocks h initial b 0#usize = ok true) :
    initial = true ∧ NoSideExit row h := by
  let checked (n : Nat) := ∀ i instr target, i < n → row.instrs.val[i]? = some instr →
    opt.ir.instr_side_exit instr = ok (some target) → target.val ≠ h.val
  unfold opt.bsm.hoist_one_loop1_loop0 at run
  refine loop_partial _ (fun (flag, q) => flag = true → initial = true ∧ checked q.val)
    (fun flag => flag = true → initial = true ∧ NoSideExit row h) ?_ _ (by simp [checked]) _ run rfl
  rintro ⟨flag, q⟩ prior
  constructor
  · intro out stop good
    simp only [opt.bsm.hoist_one_loop1_loop0.body] at stop
    obtain ⟨cur, read, stop⟩ := (bind_eq_ok _ _ _).mp stop
    cases Option.some.inj ((read_row read).symm.trans atRow)
    split at stop
    · simp [bind_eq_ok] at stop
    · rename_i outside
      cases Result.ok_injective stop
      obtain ⟨initialGood, all⟩ := prior good
      refine ⟨initialGood, fun i instr target found side => all i instr target ?_ found side⟩
      have bound := (List.getElem?_eq_some_iff.mp found).1
      have finish : row.instrs.val.length ≤ q.val := by simpa using outside
      omega
  · rintro ⟨out, next⟩ step good
    subst out
    simp only [opt.bsm.hoist_one_loop1_loop0.body, lift, bind_ok] at step
    obtain ⟨cur, read, step⟩ := (bind_eq_ok _ _ _).mp step
    cases Option.some.inj ((read_row read).symm.trans atRow)
    split at step
    · obtain ⟨instr, atInstr, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨exit, side, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, accepted, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, inc, step⟩ := (bind_eq_ok _ _ _).mp step
      cases Result.ok_injective step
      have oldFlag : flag = true := by
        cases exit with
        | none => exact Result.ok_injective accepted
        | some dst =>
          change (if UScalar.cast .Usize dst = h then ok false else ok flag) = ok true at accepted
          split at accepted
          · cases Result.ok_injective accepted
          · exact Result.ok_injective accepted
      obtain ⟨initialGood, all⟩ := prior oldFlag
      refine ⟨initialGood, fun i body target within found exits => ?_⟩
      by_cases earlier : i < q.val
      · exact all i body target earlier found exits
      · have same : i = q.val := by have := add1_ok _ _ inc; omega
        subst i
        cases Option.some.inj ((read_row atInstr).symm.trans found)
        rw [side] at exits
        cases Result.ok_injective exits
        change (if UScalar.cast .Usize target = h then ok false else ok flag) = ok true at accepted
        split at accepted
        · cases Result.ok_injective accepted
        · rename_i distinct
          exact fun same => distinct (UScalar.eq_of_val_eq (by rwa [cast_usize]))
    · cases Result.ok_injective step

theorem no_side_entries {blocks : Specret.Blocks} {h : Usize} {initial : Bool}
    (run : opt.bsm.hoist_one_loop1 blocks h initial 0#usize = ok true) :
    initial = true ∧ ∀ (b : Nat) row, blocks.val[b]? = some row → NoSideExit row h := by
  let checked (n : Nat) := ∀ b row, b < n → blocks.val[b]? = some row → NoSideExit row h
  unfold opt.bsm.hoist_one_loop1 at run
  refine loop_partial _ (fun (flag, i) => flag = true → initial = true ∧ checked i.val)
    (fun flag => flag = true → initial = true ∧
      ∀ (b : Nat) row, blocks.val[b]? = some row → NoSideExit row h)
    ?_ _ (by simp [checked]) _ run rfl
  rintro ⟨flag, i⟩ prior
  constructor
  · intro out stop good
    simp only [opt.bsm.hoist_one_loop1.body] at stop
    split at stop
    · simp [bind_eq_ok] at stop
    · rename_i outside
      cases Result.ok_injective stop
      obtain ⟨initialGood, all⟩ := prior good
      refine ⟨initialGood, fun b row found => all b row ?_ found⟩
      have bound := (List.getElem?_eq_some_iff.mp found).1
      have finish : blocks.val.length ≤ i.val := by simpa using outside
      omega
  · rintro ⟨out, next⟩ step good
    subst out
    simp only [opt.bsm.hoist_one_loop1.body] at step
    split at step
    · obtain ⟨_, scan, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, inc, step⟩ := (bind_eq_ok _ _ _).mp step
      cases Result.ok_injective step
      have inside : i.val < blocks.val.length := by assumption
      have indexed := List.getElem?_eq_getElem inside
      obtain ⟨oldFlag, blockGood⟩ := no_side_exit_block indexed scan
      obtain ⟨initialGood, all⟩ := prior oldFlag
      refine ⟨initialGood, fun b row within found => ?_⟩
      by_cases old : b < i.val
      · exact all b row old found
      · have same : b = i.val := by have := add1_ok _ _ inc; omega
        subst b
        cases Option.some.inj (indexed.symm.trans found)
        exact blockGood
    · cases Result.ok_injective step

end BeamcProofs.Opt.Extracted.Bsm
