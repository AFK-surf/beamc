import BeamcProofs.Opt.FullPassSound.Fold.ExecutablePath
import BeamcProofs.Opt.FullPassSound.Fold.Rederive
import BeamcProofs.Opt.FullPassSound.Fold.Replay

namespace BeamcProofs.Opt.FullPassSound.Fold

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open BeamcCore.Opt.InterfProofs (bmem)
open Spec FullMachine FullSsa Gvn

variable {input output : ssa.SsaProgram} {fi : Usize}
  {initial final : opt.facts.Facts} {useExec : Bool}
  {run : FoldExecution input output fi initial final useExec} {source target : Program}
  {runtime : Runtime World}

/-- With executable pruning disabled, Fold always processes the source row. -/
theorem LinkedFold.live_without_pruning (lowered : LinkedFold run source target)
    (disabled : useExec = false) : FoldLiveRows lowered runtime := by
  unfold FoldLiveRows
  intros
  exact .inl disabled

/-- The all-executable bitmap used when the checker downgrades a function
survives the actual Fold rederivation. -/
theorem LinkedFold.live_of_full_bitmap (lowered : LinkedFold run source target)
    (all : ∀ row : Usize, row.val < run.original.blocks.val.length →
      execContains initial fi row true) :
    FoldLiveRows lowered runtime := by
  intro state process args row block column history atRow pc inside
  have width := (List.getElem?_eq_some_iff.mp atRow).1
  rw [lowered.original] at width
  apply Or.inr
  simpa only [execContains, (production_rederive_tables run.refined).2.1] using all row width

/-- The stable accepting round and the subsequent dead-fact cleanup share
the executable table. Fold's instruction rederivation keeps that table,
so the exact reachable source row stays active in the final sweep. -/
theorem LinkedFold.live_of_checked_bitmap (lowered : LinkedFold run source target)
    {round : opt.facts.Facts} {values : alloc.vec.Vec witness.ValFact}
    {bits : opt.util.BitSet} {seen : Nat → Prop} {bad bad' : opt.facts.Marks}
    (verified : ssa.verify.verify_code lowered.edit.original = ok 0#u8)
    (rowFit : lowered.edit.original.blocks.val.length ≤ 2 ^ 32)
    (codeFit : instructionCount lowered.edit.original.blocks.val < 2 ^ 32)
    (edgesFit : ∀ g, ssa.verify.build_segments lowered.edit.original = ok g →
      g.slist.val.length < 2 ^ 32)
    (cleanup : initial.exec = round.exec)
    (stored : round.vals.val[fi.val]? = some values)
    (bitmap : round.exec.val[fi.val]? = some bits)
    (walked : ExecutableRun lowered.edit.original run.definitions.deref values.deref seen [])
    (marks : ∀ b, seen b ↔ bmem bits b = true)
    (accepted : bmem round.accepted fi.val = true)
    (checked : opt.facts.check_function input fi run.definitions.deref round bad = ok (false, bad'))
    (known : ValueFacts (ReferenceSlotValues lowered.code.original runtime fi) round.vals) :
    FoldLiveRows lowered runtime := by
  intro state process args row block column history atRow pc inside
  have definitions := run.defSites
  have located := run.sourceAt
  rw [← lowered.original] at definitions located
  have live := reference_checked_executable lowered.code.original verified rowFit codeFit edgesFit
    definitions located stored bitmap walked marks accepted checked known history atRow pc inside
  apply Or.inr
  simpa only [execContains, (production_rederive_tables run.refined).2.1, cleanup] using live

end BeamcProofs.Opt.FullPassSound.Fold
