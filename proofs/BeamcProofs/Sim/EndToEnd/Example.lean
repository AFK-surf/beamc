/- A concrete BEAM start and integer return used to exercise both byte decoders. -/
import BeamcProofs.Sim.EndToEnd.Observe

namespace BeamcProofs.Sim.EndToEnd

open Spec
open Spec.Mach (LTS Star CompilerCorrect beamLTS)

def exampleBeam : Beam.Code := #[.move (.int 42) (.x 0), .ret]

def exampleStart : Beam.State := ⟨0, fun _ => none, [], [], 4000⟩

def exampleReturn : Beam.State :=
  { exampleStart with pc := 1, xs := fun r => if r = 0 then some (.int 42) else none }

theorem example_correct {I : LTS} {k : Convention I} {start finish : I.St}
    (h : BytePath I k start [] finish)
    (hf : k.result finish = some (.val (.int 42))) :
    CompilerCorrect exampleBeam (observed I k) exampleStart start := by
  let R : Beam.State → I.St → Prop := fun s i =>
    (s = exampleStart ∧ i = start) ∨ (s = exampleReturn ∧ i = finish)
  refine ⟨R, ⟨?_, ?_⟩, Or.inl ⟨rfl, rfl⟩⟩
  · intro s i hi e s' hs
    rcases hi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · obtain ⟨ev, he, rfl⟩ := hs
      have hs' : Beam.stepBeam exampleBeam exampleStart = .next none exampleReturn := rfl
      rw [hs'] at he
      cases he
      exact ⟨finish, h.observed, Or.inr ⟨rfl, rfl⟩⟩
    · obtain ⟨ev, he, _⟩ := hs
      have hs' : Beam.stepBeam exampleBeam exampleReturn = .done (.val (.int 42)) := rfl
      rw [hs'] at he
      cases he
  · intro s i o hi hs
    rcases hi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · change Beam.stepBeam exampleBeam exampleStart = .done o at hs
      have hs' : Beam.stepBeam exampleBeam exampleStart = .next none exampleReturn := rfl
      rw [hs'] at hs
      cases hs
    · change Beam.stepBeam exampleBeam exampleReturn = .done o at hs
      have hs' : Beam.stepBeam exampleBeam exampleReturn = .done (.val (.int 42)) := rfl
      rw [hs'] at hs
      cases hs
      exact ⟨_, .refl _, hf⟩

/-- This example's caller accepts a return from the agreed exit with the expected
integer value in the result register. -/
def exampleConvention {I : LTS} (pc : I.St → Nat) (value : I.St → BitVec 64)
    (exit : Nat) : Convention I :=
  ⟨pc, fun s => if pc s = exit ∧ value s = 42 then some (.val (.int 42)) else none, fun _ _ => none⟩

theorem example_raw_correct {I : LTS} (pc : I.St → Nat) (value : I.St → BitVec 64)
    {start finish : I.St} (h : Star I start [] finish) (hv : value finish = 42) :
    CompilerCorrect exampleBeam (observed I (exampleConvention pc value (pc finish))) exampleStart start := by
  let k := exampleConvention pc value (pc finish)
  have hf : k.result finish = some (.val (.int 42)) := by simp [k, exampleConvention, hv]
  have stop : ∀ {a b tr}, Star I a tr b → tr = [] → k.result b = some (.val (.int 42)) →
      ∃ t, BytePath I k a [] t ∧ k.result t = some (.val (.int 42)) := by
    intro a b tr hr
    induction hr with
    | refl => exact fun _ hf => ⟨_, .nil _, hf⟩
    | @step a b _ ev tr he _ ih =>
      intro ht hfinal
      have htail := List.append_eq_nil_iff.mp ht
      by_cases hg : pc a = pc finish ∧ value a = 42
      · exact ⟨a, .nil _, by simp [k, exampleConvention, hg]⟩
      · have ha : k.result a = none := by simp only [k, exampleConvention, if_neg hg]
        cases ev with
        | some => simp at htail
        | none =>
          obtain ⟨t, hpath, hreturn⟩ := ih htail.2 hfinal
          exact ⟨t, BytePath.cons ha he hpath, hreturn⟩
  obtain ⟨t, hpath, hreturn⟩ := stop h rfl hf
  exact example_correct hpath hreturn

end BeamcProofs.Sim.EndToEnd
