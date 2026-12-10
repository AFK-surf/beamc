/-
# Resumable refinement: one stage of the chain

`StageResumable` is the obligation shape of every SSA → SSA stage (each optimizer stage,
`lower_rt`): from every valid exported call the output refines the input through a `SafeHop`.
It lives here, outside `Top/`, so stage proofs can state their conclusion without importing the
backend. Names and the namespace (`BeamcProofs.Top`) are those of `Top/Obligations.lean`, where
the scoreboard uses it.
-/
import BeamcProofs.Refine.Resumable
import BeamcProofs.Opt.Extracted.CoreToFullSsa
import BeamcProofs.Opt.Extracted.CoreToFullSsaExtAgree
import BeamcProofs.Opt.FullPassSound.Pipeline

namespace BeamcProofs.Top

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open BeamcProofs.Spec FullMachine
open BeamcProofs.Opt.FullPassSound (ExportedCall)
open BeamcProofs.Opt.Extracted

variable {World : Type}

/-- One stage of the chain, resumably: the `FullSsa` meanings `A` of `a` and `B` of `b` exist
(through the full-form translation `CoreToFullSsa.programExt`; a stage proved on the reference
translation `CoreToFullSsa.program` carries over by `programExt_of_program`),
`b` keeps the atom table, function signatures and exported entries of `a`, and from every valid
exported call `B` refines `A` through a `ResumableHop` between the two entry states, owed when
`A` is safe from that entry (`SafeHop`: a stage may change behavior BEAM leaves undefined). -/
def StageResumable (runtime : Runtime World) (external : Exports) (a b : ssa.SsaProgram) : Prop :=
  ∃ A B, CoreToFullSsa.programExt a external = some A ∧ CoreToFullSsa.programExt b external = some B ∧
    B.atomTable = A.atomTable ∧ funSignatures B.funs = funSignatures A.funs ∧
    (∀ call : ExportedCall, (call.entry B).isSome = (call.entry A).isSome) ∧
    ∀ (call : ExportedCall) (process : Process World) s t, A.RuntimeLinked runtime →
      call.ValidFor A → call.entry A = some s → call.entry B = some t →
      SafeHop (FullSsa.step runtime B) (FullSsa.step runtime A)
        (State.initial t process call.args) (State.initial s process call.args)

theorem StageResumable.trans {runtime : Runtime World} {external : Exports} {a b c : ssa.SsaProgram}
    (first : StageResumable runtime external a b) (second : StageResumable runtime external b c) :
    StageResumable runtime external a c := by
  obtain ⟨A, B, ha, hb, atomsAB, sigAB, entriesAB, hopAB⟩ := first
  obtain ⟨B', C, hb', hc, atomsBC, sigBC, entriesBC, hopBC⟩ := second
  obtain rfl := Option.some.inj (hb.symm.trans hb')
  refine ⟨A, C, ha, hc, atomsBC.trans atomsAB, sigBC.trans sigAB,
    fun call => (entriesBC call).trans (entriesAB call), ?_⟩
  intro call process s u linked valid hs hu
  have present : (call.entry B).isSome := by rw [entriesAB call, hs]; rfl
  obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp present
  have linkedB : B.RuntimeLinked runtime := FullSsa.Program.runtimeLinked_of_atoms atomsAB linked
  have validB : call.ValidFor B := by
    unfold ExportedCall.ValidFor at valid ⊢
    rw [sigAB]
    exact valid
  exact SafeHop.trans (hopAB call process s t linked valid hs ht)
    (hopBC call process t u linkedB validB ht hu)

/-- A stage that leaves the program unchanged: every valid entry refines itself. -/
theorem StageResumable.refl {runtime : Runtime World} {external : Exports} {a : ssa.SsaProgram}
    {A : FullSsa.Program} (lowered : CoreToFullSsa.programExt a external = some A) :
    StageResumable runtime external a a := by
  refine ⟨A, A, lowered, lowered, rfl, rfl, fun _ => rfl, ?_⟩
  intro call process s t _ _ hs ht
  rw [hs] at ht
  cases ht
  exact fun _ => ⟨ResumableHop.refl _ _⟩

end BeamcProofs.Top
