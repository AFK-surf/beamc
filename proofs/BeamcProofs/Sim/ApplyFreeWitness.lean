import BeamcProofs.Spec.ApplyFree

/-!
# `StartsApplyFree` can hold where a store is read, and does not hold of every world

A runtime whose world is one stored term. `erlang:display/1` stands for a write and answers `true`,
`erlang:nif_error/1` for a read and returns what is stored: no builtin of `applyFreeBasis` reads a
store yet (`persistent_term:get/1` is to be the first).
-/

namespace BeamcProofs.Sim.ApplyFree

open BeamcProofs.Spec

namespace StoreWitness

def names : Nat → String
  | 0 => "erlang"
  | 1 => "display"
  | 2 => "nif_error"
  | 3 => "apply"
  | _ => ""

/-- `fun erlang:apply/2`. -/
def bad : FullVal := .fn (.exported 0 3 2) []

def runtime : Runtime FullVal where
  atoms := ⟨0, 99⟩
  tryClauseAtom := 0
  exceptionExitAtom := 0
  infinityAtom := 0
  timeoutValueAtom := 0
  allAtom := 0
  invokeBif := fun store request =>
    match request.funAtom, request.args with
    | 1, [v] => (.returned (.atom 1), v)
    | _, _ => (.returned store, store)
  send := fun store _ _ m => (.returned m, store)
  wait := fun store _ _ => (.blocked, store)

theorem bad_not : ¬ bad.ApplyFree names := by
  intro h
  exact h.not_apply rfl ⟨rfl, rfl, .inl rfl⟩

/-- The clause for every world (R-RT-BIF-APPLYFREE before this file) is false of it: a world can hold
`fun erlang:apply/2`. -/
theorem not_every_world : ¬ ∀ world callerMod m f (args : List FullVal),
    (names m, names f, args.length) ∈ applyFreeBasis → (∀ a ∈ args, a.ApplyFree names) →
    (runtime.bifStep world callerMod m f args).1.ApplyFree names :=
  fun h => bad_not (h bad 0 0 2 [.nil] (by decide) (by simp))

/-- The invariant is "what is stored is `ApplyFree`". -/
theorem kept : WorldStoreApplyFree names runtime (·.ApplyFree names) where
  builtin w c m f args hw _ ha := by
    unfold Runtime.bifStep
    simp only [runtime, pureOutcome, pureBif, pureArith, pureTyped, List.getElem?_nil, Option.map_none, BifRequest.at]
    split
    · exact ⟨.atom 1, ha _ (List.mem_singleton_self _)⟩
    · exact ⟨hw, hw⟩
  send w _ _ _ hw _ _ := ⟨fun _ h => (by cases h), hw⟩
  wait w _ _ hw := ⟨fun _ h => (by cases h), hw⟩
  fetch w _ hw := ⟨fun _ h => (by cases h), fun _ h => (by cases h), hw⟩
  pending _ _ _ h := by cases h

/-- It holds from a clean store and not from every world. -/
theorem starts : StartsApplyFree names runtime .nil := ⟨_, kept, .nil⟩

theorem not_starts_bad : ¬ StartsApplyFree names runtime bad := by
  rintro ⟨ok, h, hw⟩
  exact bad_not (h.builtin bad 0 0 2 [.nil] hw (by decide) (by simp)).1

/-- A write and then a read of what it stored. -/
theorem write_then_read :
    let w := (runtime.bifStep .nil 0 0 1 [.int 7]).2.1
    (runtime.bifStep w 0 0 2 [.nil]).1 = .returned (.int 7) := rfl

end StoreWitness

end BeamcProofs.Sim.ApplyFree
