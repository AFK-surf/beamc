import BeamcProofs.Sim.SsaToMach.CheckedBlockBytes
import BeamcProofs.Sim.EndToEnd.ChargedReturnWitness

/-!
A checked entry and a forward conditional wrap the two return rows read from
the real Fold output. The other arm exercises known-integer Add. The wrapper
uses the reference placement rule and is separate from the optimizer output.
-/

namespace BeamcProofs.Sim.SsaToMach.CheckedBlockWitness

open Aeneas.Std Result beamc_core
open BeamcProofs.Spec
open BeamcProofs.Sim.EndToEnd (exampleMachine x86Init a64Init)
open BeamcProofs.Sim.EndToEnd.OptimizerWitness (optimizerEntry foldedLayout sourceEntry arithVerified)
open Opt.FullPassSound.ProductionDriverStages
  (arithConstRuntime arithFoldAfterFullSsa arithConstLinkage arithConstBytes arithConstFullBeam
    arithConstBeamModule arithConstBytes_decode arithConstBeamModule_representable)
open Opt.FullPassSound (eraseRuntimeEvents eraseRuntimeEvents_append)
open CheckedBlock (Site StackWindow x86Reload a64Reload)
open CheckedReturn (IntExpr)

private def entryBlock : List FullSsa.Block :=
  [.control (.checkReductions 1), .control (.checkReductions 2),
    .control (.condBr (.param 1) ⟨2, []⟩ ⟨4, []⟩)]

private def head : List FullSsa.Block :=
  ReductionPlacement.place true entryBlock

private def foldedRows : List FullSsa.Block :=
  (arithFoldAfterFullSsa.blocks optimizerEntry.currentModule).toList.take 2

private def added : IntExpr := .add 15 12

def program : FullSsa.Program :=
  { arithFoldAfterFullSsa with
    blocks modAtom := if modAtom = optimizerEntry.currentModule then
      (head ++ foldedRows ++ [FullSsa.Block.prim (added.block 0), FullSsa.Block.control (.ret (.param 1))]).toArray
      else arithFoldAfterFullSsa.blocks modAtom }

def entry (budget : Nat) (value : Bool) : FullMachine.State Unit :=
  FullMachine.State.initial optimizerEntry.frame.point { optimizerEntry.process with reds := budget } [.bool value]

def site (budget : Nat) (value : Bool) : Site program arithConstRuntime (entry budget value) where
  cost := ReductionPlacement.debitImmediate (ReductionPlacement.entryCost true entryBlock)
  positive := by change 0 < (3 : Int); decide
  encodable := by change (3 : Int) < 4096; decide
  check := rfl
  condition := .param 1
  yes := 2
  no := 4
  yesForward := by change 1 < 2; decide
  noForward := by change 1 < 4; decide
  branch := rfl
  yesReturn :=
    { expr := foldedReturnSite.expr
      slot := foldedReturnSite.slot
      fits := foldedReturnSite.fits
      body := rfl
      terminal := .inr rfl
      outermost := rfl }
  noReturn :=
    { expr := added
      slot := 0
      fits := by decide
      body := rfl
      terminal := .inl rfl
      outermost := rfl }

theorem foldedWord (budget : Nat) (value : Bool) :
    (site budget value).yesReturn.word = foldedReturnSite.word := rfl

theorem returnedValue (budget : Nat) (value : Bool) :
    ((site budget value).word value).bv = 27 := by
  cases value <;> rfl

private theorem originalReturn :
    ∃ fuel events,
      TracedStep.run (FullBeam.step arithConstRuntime arithConstFullBeam) fuel sourceEntry =
        (events, some (.inl (.returned (.int foldedReturnSite.word.bv.toInt)))) ∧
      eraseRuntimeEvents events = eraseRuntimeEvents [.evReturn (.int foldedReturnSite.word.bv.toInt)] := by
  let word := foldedReturnSite.word.bv.toInt
  have compute := foldedReturnSite.compute arithConstRuntime foldedLayout
  have finish := foldedReturnSite.finish arithConstRuntime foldedLayout
  rw [FullTrace.step_correct] at compute finish
  have run : TracedStep.run (FullSsa.step arithConstRuntime arithFoldAfterFullSsa) 2 optimizerEntry =
      ([.evReturn (.int word)], some (.inl (.returned (.int word)))) := by
    simp only [TracedStep.run, compute, finish, List.nil_append, word]
  obtain ⟨fuel, events, observed, trace⟩ := arithVerified.refines.2 _ _ _ run
  rw [BeamToSsa.FullTrace.run_simulates] at observed
  exact ⟨fuel, events, observed, trace⟩

def BeamReturn (budget : Nat) (I : Mach.LTS) (reds : RedsBackend I.St)
    (reload : I.St → I.St) (result : I.St → BitVec 64) (cpu : I.St) : Prop :=
  BeamToSsa.ByteProgram arithConstLinkage arithConstBytes arithConstFullBeam ∧
  ∃ debit saved last fuel events,
    let taken := decide (budget ≤ 3)
    let ret := FullVal.int (result last).toInt
    reds.check cpu 3 taken debit ∧
    Mach.Star I debit [] saved ∧
    Mach.Star I (if taken then reload saved else saved) [] last ∧
    ret = .int 27 ∧
    TracedStep.run (FullBeam.step arithConstRuntime arithConstFullBeam) fuel sourceEntry =
      (events, some (.inl (.returned ret))) ∧
    eraseRuntimeEvents events = eraseRuntimeEvents (yieldTrace taken ++ [.evReturn ret])

/-- The reached native return value and the scheduler-erased native events
agree with a run of the decoded BEAM program. Both return arms compute the
word certified by the real optimization of the original program. -/
theorem matches_beam {budget value} {I : Mach.LTS} {reds : RedsBackend I.St}
    {reload : I.St → I.St} {result : I.St → BitVec 64} {address : Nat → Nat} {cpu : I.St}
    (run : (site budget value).Refines foldedLayout value I reds reload result address cpu) :
    BeamReturn budget I reds reload result cpu := by
  obtain ⟨_, debit, saved, last, _, check, _, save, _, _, suffix, _, valueAtReturn, _, _⟩ := run
  obtain ⟨fuel, events, observed, trace⟩ := originalReturn
  have same : result last = foldedReturnSite.word.bv :=
    valueAtReturn.trans ((returnedValue budget value).trans (show foldedReturnSite.word.bv = 27 from rfl).symm)
  refine ⟨⟨arithConstBeamModule, arithConstBytes_decode, arithConstBeamModule_representable⟩,
    debit, saved, last, fuel, events, check, save, suffix, ?_, ?_, ?_⟩
  · rw [same]
    rfl
  · rw [same]
    exact observed
  · rw [same, trace, eraseRuntimeEvents_append]
    cases decide (budget ≤ 3) <;> rfl

def machine (reds : U8) (budget : BitVec 64) (value : Bool) : MState :=
  (exampleMachine.set 1 (boolWord value)).set reds.val budget

private theorem budgetMatches {reg : U8} (budget : BitVec 64) (value : Bool) (nonnegative : 0 ≤ budget.toInt) :
    ((machine reg budget value).regs reg.val).toInt = (entry budget.toInt.toNat value).process.reds := by
  simp [machine, MState.set, entry, FullMachine.State.initial, Int.toNat_of_nonneg nonnegative]

theorem x86 (budget : BitVec 64) (value : Bool) (clobber : Nat → BitVec 64)
    (coldFlags : X86Flags) (returnAddr : BitVec 64) (nonnegative : 0 ≤ budget.toInt) :
    let region := site budget.toInt.toNat value
    ∃ out e address,
      encode.x86_64.emit_ops ⟨alloc.vec.Vec.new _⟩ (region.ops 14#u8) 5#u32 0#usize 0#u32 = ok (out, e) ∧
      out.bad = false ∧
      region.Refines foldedLayout value (x86LTS e.buf.val) (x86RedsBackend e.buf.val) (x86Reload clobber coldFlags (StackWindow.callSlot returnAddr))
        (fun cpu => cpu.r 0) address (x86Init address (machine 14#u8 budget value)) ∧
      BeamReturn budget.toInt.toNat (x86LTS e.buf.val) (x86RedsBackend e.buf.val) (x86Reload clobber coldFlags (StackWindow.callSlot returnAddr))
        (fun cpu => cpu.r 0) (x86Init address (machine 14#u8 budget value)) := by
  obtain ⟨out, e, address, emitted, valid, execution⟩ :=
    (site budget.toInt.toNat value).x86 foldedLayout (machine 14#u8 budget value) value clobber coldFlags
      (StackWindow.callSlot returnAddr) rfl rfl
      (budgetMatches budget value nonnegative) rfl rfl
  exact ⟨out, e, address, emitted, valid, execution, matches_beam execution⟩

theorem a64 (budget : BitVec 64) (value : Bool) (clobber : Nat → BitVec 64)
    (coldFlags : NZCV) (nonnegative : 0 ≤ budget.toInt) :
    let region := site budget.toInt.toNat value
    ∃ out e address,
      encode.aarch64.emit_ops ⟨alloc.vec.Vec.new _⟩ (region.ops 27#u8) 5#u32 0#usize 0#u32 = ok (out, e) ∧
      out.bad = false ∧
      region.Refines foldedLayout value (a64LTS e.buf.val) (a64RedsBackend e.buf.val) (a64Reload clobber coldFlags StackWindow.empty)
        (fun cpu => cpu.x 0) address (a64Init address (machine 27#u8 budget value)) ∧
      BeamReturn budget.toInt.toNat (a64LTS e.buf.val) (a64RedsBackend e.buf.val) (a64Reload clobber coldFlags StackWindow.empty)
        (fun cpu => cpu.x 0) (a64Init address (machine 27#u8 budget value)) := by
  obtain ⟨out, e, address, emitted, valid, execution⟩ :=
    (site budget.toInt.toNat value).a64 foldedLayout (machine 27#u8 budget value) value clobber coldFlags StackWindow.empty rfl rfl
      (budgetMatches budget value nonnegative) rfl rfl
  exact ⟨out, e, address, emitted, valid, execution, matches_beam execution⟩

end BeamcProofs.Sim.SsaToMach.CheckedBlockWitness
