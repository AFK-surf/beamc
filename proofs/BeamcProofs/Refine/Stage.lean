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
(through the full-form translation `CoreToFullSsa.programExt` under the run's FunT index table
`funIndex`, the same on both sides: `lower_rt` and the optimizer keep the module and `FuncId` of
every existing function (a function they add has no FunT row); a stage proved on the reference
translation `CoreToFullSsa.program` carries over by `programExt_of_program`),
`b` keeps the atom table, function signatures and exported entries of `a`, and from every valid
exported call `B` refines `A` through a `ResumableHop` between the two entry states, owed when
`A` is safe from that entry (`SafeHop`: a stage may change behavior BEAM leaves undefined). -/
def StageResumable (runtime : Runtime World) (external : Exports)
    (funIndex : Option CoreToFullSsa.FunIndexTable) (a b : ssa.SsaProgram) : Prop :=
  ∃ A B, CoreToFullSsa.programExt a external funIndex = some A ∧
    CoreToFullSsa.programExt b external funIndex = some B ∧
    B.atomTable = A.atomTable ∧ funSignatures B.funs = funSignatures A.funs ∧
    (∀ call : ExportedCall, (call.entry B).isSome = (call.entry A).isSome) ∧
    ∀ (call : ExportedCall) (process : Process World) s t, A.RuntimeLinked runtime →
      call.ValidFor A → call.entry A = some s → call.entry B = some t →
      SafeHop (FullSsa.step runtime B) (FullSsa.step runtime A)
        (State.initial t process call.args) (State.initial s process call.args)

theorem StageResumable.trans {runtime : Runtime World} {external : Exports}
    {funIndex : Option CoreToFullSsa.FunIndexTable} {a b c : ssa.SsaProgram}
    (first : StageResumable runtime external funIndex a b)
    (second : StageResumable runtime external funIndex b c) :
    StageResumable runtime external funIndex a c := by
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
theorem StageResumable.refl {runtime : Runtime World} {external : Exports}
    {funIndex : Option CoreToFullSsa.FunIndexTable} {a : ssa.SsaProgram}
    {A : FullSsa.Program} (lowered : CoreToFullSsa.programExt a external funIndex = some A) :
    StageResumable runtime external funIndex a a := by
  refine ⟨A, A, lowered, lowered, rfl, rfl, fun _ => rfl, ?_⟩
  intro call process s t _ _ hs ht
  rw [hs] at ht
  cases ht
  exact fun _ => ⟨ResumableHop.refl _ _⟩

/-! ## Entries of local funs

A process may start at a local fun (`spawn(fun () -> ... end)`), which no export names: `ExportedCall` cannot say it.
`StageLocalResumable` is the same obligation at the entries of the fun table. -/

/-- One stage of the chain, resumably, **from every entry of the fun table**: `b` keeps the signatures of `a`, and
where both tables have the fun `index` of module `modAtom`, `B` started at its entry refines `A` started at its entry,
for any arguments, when `A` is safe from there. -/
def StageLocalResumable (runtime : Runtime World) (external : Exports)
    (funIndex : Option CoreToFullSsa.FunIndexTable) (a b : ssa.SsaProgram) : Prop :=
  ∃ A B, CoreToFullSsa.programExt a external funIndex = some A ∧
    CoreToFullSsa.programExt b external funIndex = some B ∧
    funSignatures B.funs = funSignatures A.funs ∧
    ∀ (modAtom index : Nat) (source target : LocalFunEntry) (process : Process World) (args : List FullVal),
      A.funs modAtom index = some source → B.funs modAtom index = some target →
      SafeHop (FullSsa.step runtime B) (FullSsa.step runtime A)
        (State.initial ⟨modAtom, target.pc⟩ process args) (State.initial ⟨modAtom, source.pc⟩ process args)

/-- Tables of equal signatures have the same funs. -/
theorem funEntry_of_signatures {F G : FunEntries} (same : funSignatures G = funSignatures F)
    {modAtom index : Nat} {entry : LocalFunEntry} (found : F modAtom index = some entry) :
    ∃ other, G modAtom index = some other ∧ other.signature = entry.signature := by
  have row := congrFun (congrFun same modAtom) index
  simp only [funSignatures, found, Option.map_some, Option.map_eq_some_iff] at row
  exact row

theorem StageLocalResumable.trans {runtime : Runtime World} {external : Exports}
    {funIndex : Option CoreToFullSsa.FunIndexTable} {a b c : ssa.SsaProgram}
    (first : StageLocalResumable runtime external funIndex a b)
    (second : StageLocalResumable runtime external funIndex b c) :
    StageLocalResumable runtime external funIndex a c := by
  obtain ⟨A, B, ha, hb, sigAB, hopAB⟩ := first
  obtain ⟨B', C, hb', hc, sigBC, hopBC⟩ := second
  obtain rfl := Option.some.inj (hb.symm.trans hb')
  refine ⟨A, C, ha, hc, sigBC.trans sigAB, ?_⟩
  intro modAtom index source target process args hs hu
  obtain ⟨middle, hm, _⟩ := funEntry_of_signatures sigAB hs
  exact SafeHop.trans (hopAB modAtom index source middle process args hs hm)
    (hopBC modAtom index middle target process args hm hu)

theorem StageLocalResumable.refl {runtime : Runtime World} {external : Exports}
    {funIndex : Option CoreToFullSsa.FunIndexTable} {a : ssa.SsaProgram}
    {A : FullSsa.Program} (lowered : CoreToFullSsa.programExt a external funIndex = some A) :
    StageLocalResumable runtime external funIndex a a := by
  refine ⟨A, A, lowered, lowered, rfl, ?_⟩
  intro _ _ source target _ _ hs ht
  obtain rfl := Option.some.inj (hs.symm.trans ht)
  exact fun _ => ⟨ResumableHop.refl _ _⟩

/-- A stage from both kinds of entry: every valid exported call and every local fun. -/
def StageEntered (runtime : Runtime World) (external : Exports)
    (funIndex : Option CoreToFullSsa.FunIndexTable) (a b : ssa.SsaProgram) : Prop :=
  StageResumable runtime external funIndex a b ∧ StageLocalResumable runtime external funIndex a b

theorem StageEntered.trans {runtime : Runtime World} {external : Exports}
    {funIndex : Option CoreToFullSsa.FunIndexTable} {a b c : ssa.SsaProgram}
    (first : StageEntered runtime external funIndex a b) (second : StageEntered runtime external funIndex b c) :
    StageEntered runtime external funIndex a c :=
  ⟨first.1.trans second.1, first.2.trans second.2⟩

theorem StageEntered.refl {runtime : Runtime World} {external : Exports}
    {funIndex : Option CoreToFullSsa.FunIndexTable} {a : ssa.SsaProgram}
    {A : FullSsa.Program} (lowered : CoreToFullSsa.programExt a external funIndex = some A) :
    StageEntered runtime external funIndex a a :=
  ⟨.refl lowered, .refl lowered⟩

end BeamcProofs.Top
