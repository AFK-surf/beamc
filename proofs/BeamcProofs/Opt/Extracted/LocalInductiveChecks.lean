import BeamcProofs.Opt.FactsCheckSound
import BeamcProofs.Opt.Extracted.SpecretLayout

namespace BeamcProofs.Opt.Extracted.LocalInductive

open Aeneas Aeneas.Std Result ControlFlow BeamcCore.Opt
open BeamcCore.Opt.FactsCheckProofs (mloop)
open BeamcCore.Opt.InterfProofs (sidx_ok)
open BeamcProofs.Ssa (bind_eq_ok add1_ok cast_usize)
open Specret (read_row)

abbrev Fact := witness.ValFact
abbrev Values := alloc.vec.Vec ssa.ValId

theorem accepted_scan {S R : Type} (body : S → Result (ControlFlow S R)) (index : S → Nat)
    (valid : S → Bool) (answer : R → Bool) (n : Nat) (check : Nat → Prop)
    (stop : ∀ s r, body s = ok (.done r) → answer r = valid s ∧ n ≤ index s)
    (next : ∀ s t, body s = ok (.cont t) → index t = index s + 1 ∧ index s < n ∧
      (valid t = true → valid s = true ∧ check (index s)))
    {s : S} {r : R} (run : loop body s = ok r) (accepted : answer r = true) :
    valid s = true ∧ ∀ i, index s ≤ i → i < n → check i := by
  have checked := mloop body index (fun x => !valid x) (fun x => !answer x) n check
    (fun s r returned => ⟨congrArg Bool.not (stop s r returned).1, (stop s r returned).2⟩)
    (fun s t stepped => by simpa using next s t stepped) s r run (by simp [accepted])
  simpa using checked

theorem slice_read {α : Type} {s : Slice α} {i : Usize} {x : α}
    (run : Slice.index_usize s i = ok x) : s.val[i.val]? = some x := by
  obtain ⟨inside, read⟩ := sidx_ok _ _ _ run
  rw [List.getElem?_eq_getElem inside, read]

def OutputChecks (cv : Slice Fact) (out : alloc.vec.Vec Fact) (ds : Values) (q : Nat) : Prop :=
  ∀ dst, ds.val[q]? = some dst → ∃ claim, cv.val[dst.val]? = some claim ∧
    opt.facts.leq (out.val[q]?.getD .Any) claim = ok true

theorem outputs {cv : Slice Fact} {out : alloc.vec.Vec Fact} {ds : Values} {valid : Bool}
    (run : opt.fold.local_inductive_loop1_loop0_loop0 cv valid out ds 0#usize = ok true) :
    valid = true ∧ ∀ q, q < ds.val.length → OutputChecks cv out ds q := by
  unfold opt.fold.local_inductive_loop1_loop0_loop0 at run
  have checks := accepted_scan _ (fun (state : Bool × Usize) => state.2.val) Prod.fst id
    ds.val.length (OutputChecks cv out ds) ?_ ?_ run rfl
  · exact ⟨checks.1, fun q inside => checks.2 q (Nat.zero_le _) inside⟩
  · rintro ⟨good, q⟩ result stop
    simp only [opt.fold.local_inductive_loop1_loop0_loop0.body] at stop
    split at stop
    · simp [bind_eq_ok] at stop
    · rename_i complete
      cases Result.ok_injective stop
      exact ⟨rfl, by simpa using complete⟩
  · rintro ⟨good, q⟩ ⟨next, q'⟩ step
    simp only [opt.fold.local_inductive_loop1_loop0_loop0.body] at step
    split at step
    · rename_i inside
      obtain ⟨actual, inferred, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨dst, read, step⟩ := (bind_eq_ok _ _ _).mp step
      simp only [lift, bind_ok] at step
      obtain ⟨claim, declared, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨leq, ordered, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨flag, flagEq, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, advance, step⟩ := (bind_eq_ok _ _ _).mp step
      cases Result.ok_injective step
      refine ⟨add1_ok _ _ advance, inside, ?_⟩
      intro accepted
      have compared : leq = true := by
        cases leq with
        | true => rfl
        | false => cases (Result.ok_injective flagEq).trans accepted
      subst leq
      refine ⟨(Result.ok_injective flagEq).trans accepted, ?_⟩
      intro value atValue
      have same := Option.some.inj ((read_row read).symm.trans atValue)
      subst value
      refine ⟨claim, by simpa only [cast_usize] using slice_read declared, ?_⟩
      have equal : out.val[q.val]?.getD .Any = actual := by
        split at inferred
        · rw [read_row inferred]; rfl
        · rename_i absent
          have bound : out.val.length ≤ q.val := by simpa using absent
          rw [List.getElem?_eq_none bound]
          exact Result.ok_injective inferred
      rw [equal]
      exact ordered
    · cases Result.ok_injective step

end BeamcProofs.Opt.Extracted.LocalInductive
