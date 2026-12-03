import BeamcProofs.Opt.Extracted.SpecretLayout
import BeamcProofs.Opt.Extracted.Dce

namespace BeamcProofs.Opt.Extracted.InlineResolve

open Aeneas Aeneas.Std Result ControlFlow BeamcCore.Opt
open BeamcProofs.Ssa (bind_eq_ok add1_ok)
open Specret (Functions read_row open_row)

def Sizes (functions : Functions) (counts : alloc.vec.Vec Usize) (n : Nat) : Prop :=
  ∀ i f, i < n → functions.val[i]? = some f →
    ∃ size, counts.val[i]? = some size ∧ opt.ir.instr_count f = ok size

theorem build_sizes {functions : Functions} {start counts : alloc.vec.Vec Usize}
    (run : opt.inline.resolve_loop0 functions functions.len start 0#usize = ok counts) :
    Sizes functions counts functions.val.length := by
  unfold opt.inline.resolve_loop0 at run
  refine loop_partial _ (fun (rows, i) => functions.val.length ≥ i.val ∧ Sizes functions rows i.val)
    (fun rows => Sizes functions rows functions.val.length) ?_ _ ?_ _ run
  · rintro ⟨rows, i⟩ ⟨bounded, prior⟩
    constructor
    · intro result stop
      simp only [opt.inline.resolve_loop0.body] at stop
      split at stop
      · simp [bind_eq_ok] at stop
      · rename_i complete
        cases Result.ok_injective stop
        have eq : i.val = functions.val.length := le_antisymm bounded (by simpa using complete)
        exact eq ▸ prior
    · rintro ⟨result, j⟩ step
      simp only [opt.inline.resolve_loop0.body] at step
      split at step
      · rename_i inside
        obtain ⟨f, read, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨size, measured, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨⟨_, put⟩, opened, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨atCount, rfl⟩ := open_row opened
        obtain ⟨_, inc, step⟩ := (bind_eq_ok _ _ _).mp step
        cases Result.ok_injective step
        have advanced := add1_ok _ _ inc
        have inFunctions : i.val < functions.val.length := inside
        refine ⟨by omega, ?_⟩
        intro k row before found
        by_cases same : i.val = k
        · subst k
          have eq := Option.some.inj ((read_row read).symm.trans found)
          subst row
          have inCounts := (List.getElem?_eq_some_iff.mp atCount).1
          refine ⟨size, ?_, measured⟩
          rw [alloc.vec.Vec.set_val_eq, List.getElem?_set_self inCounts]
        · obtain ⟨oldSize, atSize, measured⟩ := prior k row (by omega) found
          refine ⟨oldSize, ?_, measured⟩
          rw [alloc.vec.Vec.set_val_eq, List.getElem?_set_ne same, atSize]
      · cases Result.ok_injective step
  · exact ⟨Nat.zero_le _, fun _ _ h => by simp at h⟩

end BeamcProofs.Opt.Extracted.InlineResolve
