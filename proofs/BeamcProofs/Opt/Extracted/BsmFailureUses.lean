import BeamcProofs.Opt.Extracted.BsmFailureRegion

namespace BeamcProofs.Opt.Extracted.Bsm

open Aeneas Aeneas.Std Result ControlFlow BeamcCore.Opt
open BeamcProofs.Ssa (add1_ok bind_eq_ok)
open Specret (read_row Values)

def NoRead (forbidden : Slice ssa.ValId) (used : Values) : Prop :=
  ∀ value ∈ used.val, value ∉ forbidden.val

private theorem skip_use {forbidden : Slice ssa.ValId} {used : Values} {i : Usize} {hit : Bool}
    (run : opt.bsm.reads_any_loop1_loop0 forbidden used hit i 0#usize = ok false) :
    hit = false ∧ ∀ value, used.val[i.val]? = some value → value ∉ forbidden.val := by
  let checked (n : Nat) := ∀ value, used.val[i.val]? = some value →
    ∀ j, j < n → forbidden.val[j]? ≠ some value
  unfold opt.bsm.reads_any_loop1_loop0 at run
  refine loop_partial _ (fun (flag, j) => flag = false → hit = false ∧ checked j.val)
    (fun flag => flag = false → hit = false ∧
      ∀ value, used.val[i.val]? = some value → value ∉ forbidden.val)
    ?_ _ (by simp [checked]) _ run rfl
  rintro ⟨flag, j⟩ prior
  constructor
  · intro out stop good
    simp only [opt.bsm.reads_any_loop1_loop0.body] at stop
    split at stop
    · simp [bind_eq_ok] at stop
    · rename_i outside
      cases Result.ok_injective stop
      obtain ⟨first, all⟩ := prior good
      refine ⟨first, fun value usedAt member => ?_⟩
      obtain ⟨k, indexed⟩ := List.mem_iff_getElem?.mp member
      have bound := (List.getElem?_eq_some_iff.mp indexed).1
      have finish : forbidden.val.length ≤ j.val := by simpa using outside
      exact all value usedAt k (by omega) indexed
  · rintro ⟨out, next⟩ step good
    subst out
    simp only [opt.bsm.reads_any_loop1_loop0.body, ssa.ValId.Insts.CoreCmpPartialEqValId.eq, bind_ok] at step
    split at step
    · obtain ⟨value, atValue, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨excluded, atExcluded, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, flagged, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, inc, step⟩ := (bind_eq_ok _ _ _).mp step
      cases Result.ok_injective step
      split at flagged
      · cases Result.ok_injective flagged
      · rename_i different
        obtain ⟨initial, all⟩ := prior (Result.ok_injective flagged)
        refine ⟨initial, fun x atX k inside atK => ?_⟩
        cases Option.some.inj ((read_row atValue).symm.trans atX)
        by_cases earlier : k < j.val
        · exact all _ atX k earlier atK
        · have same : k = j.val := by have := add1_ok _ _ inc; omega
          subst k
          have equality := Option.some.inj ((slice_read atExcluded).symm.trans atK)
          exact different (decide_eq_true equality.symm)
    · cases Result.ok_injective step

private theorem check_uses {forbidden : Slice ssa.ValId} {used : Values}
    (run : opt.bsm.reads_any_loop1 forbidden used false 0#usize = ok false) : NoRead forbidden used := by
  let checked (n : Nat) := ∀ (i : Nat) value, i < n → used.val[i]? = some value → value ∉ forbidden.val
  unfold opt.bsm.reads_any_loop1 at run
  refine loop_partial _ (fun (flag, i) => flag = false → checked i.val)
    (fun flag => flag = false → NoRead forbidden used) ?_ _ (by simp [checked]) _ run rfl
  rintro ⟨flag, i⟩ prior
  constructor
  · intro out stop good
    simp only [opt.bsm.reads_any_loop1.body] at stop
    split at stop
    · simp [bind_eq_ok] at stop
    · rename_i outside
      cases Result.ok_injective stop
      intro value member
      obtain ⟨j, found⟩ := List.mem_iff_getElem?.mp member
      have bound := (List.getElem?_eq_some_iff.mp found).1
      have finish : used.val.length ≤ i.val := by simpa using outside
      exact prior good j value (by omega) found
  · rintro ⟨out, next⟩ step good
    subst out
    simp only [opt.bsm.reads_any_loop1.body] at step
    split at step
    · obtain ⟨_, scan, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, inc, step⟩ := (bind_eq_ok _ _ _).mp step
      cases Result.ok_injective step
      obtain ⟨old, here⟩ := skip_use scan
      intro j value inside found
      by_cases earlier : j < i.val
      · exact prior old j value earlier found
      · have same : j = i.val := by have := add1_ok _ _ inc; omega
        exact here value (same ▸ found)
    · cases Result.ok_injective step

/-- Every block reached by the production failure traversal has a
successful operand collection followed by a disjointness check against the
header parameters. The collection includes the terminator. -/
theorem reads_any_sound {f : ssa.SsaFunction} {b : Usize} {forbidden : Slice ssa.ValId}
    (run : opt.bsm.reads_any f b forbidden = ok false) :
    ∃ (row : ssa.SsaBlock) (uses all : Values), f.blocks.val[b.val]? = some row ∧
      opt.bsm.reads_any_loop0 row (alloc.vec.Vec.new ssa.ValId) 0#usize = ok (row.term, uses) ∧
      opt.ir.term_uses row.term uses = ok all ∧ NoRead forbidden all := by
  unfold opt.bsm.reads_any at run
  obtain ⟨row, atRow, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨⟨term, uses⟩, collected, run⟩ := (bind_eq_ok _ _ _).mp run
  have termEq : term = row.term := by
    unfold opt.bsm.reads_any_loop0 at collected
    refine loop_partial _ (fun _ => True) (fun (exit, _) => exit = row.term)
      ?_ _ trivial _ collected
    rintro ⟨us, i⟩ _
    constructor
    · rintro ⟨_, _⟩ stop
      simp only [opt.bsm.reads_any_loop0.body] at stop
      split at stop
      · simp [bind_eq_ok] at stop
      · cases Result.ok_injective stop
        rfl
    · intros
      trivial
  subst term
  obtain ⟨all, terminal, run⟩ := (bind_eq_ok _ _ _).mp run
  exact ⟨row, uses, all, read_row atRow, collected, terminal, check_uses run⟩

end BeamcProofs.Opt.Extracted.Bsm
