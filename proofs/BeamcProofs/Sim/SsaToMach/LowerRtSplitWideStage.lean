/-
L1 (stage 101, Route B): **`split_wide_ops` is a resumable stage.**

`SplitCode` from its fields gives the hop `T ⊑ U` (`Step.splitHop`), so the program with the split
function `g` is a resumable stage of the program with the padded function `u`. `u` differs from
the original `f` only in heap checks (`Pad.padded_shape`), so `U ⊑ S` is `erased_stage .heap`.
-/
import BeamcProofs.Sim.SsaToMach.LowerRtSplitWideEntry
import BeamcProofs.Sim.SsaToMach.LowerRtResumable

namespace BeamcProofs.Sim.SsaToMach.LowerRtSplitWide.Stage

open Aeneas Aeneas.Std Result BeamcCore.Opt BeamcCore.LowerRt
open BeamcProofs.Spec BeamcProofs.Spec.FullSsa
open BeamcProofs.Opt.Extracted.CoreToFullSsa
open BeamcProofs.Opt.Extracted.Pipeline (replaceFunction)
open BeamcProofs.Sim.SsaToMach.StackMapCheck.LiveStep (TransferTotal)
open Outer Pad Rows3 Congr Twin Sites LinkCongr ProgramLevel Dispatch Step Chain RowsAt Chains Code Shared
  Live Entry

variable {p : ssa.SsaProgram} {slot : Usize} {f g u : ssa.SsaFunction}

/-- **The split code.** -/
theorem splitCode (s : Setup p slot f g u) {external : FullMachine.Exports} {TT UU : FullSsa.Program}
    (hT : program (funIndex := none) (replaceFunction p slot g) external = some TT)
    (hU : program (funIndex := none) (replaceFunction p slot u) external = some UU) (ff : FFacts f) (fu : FUses f)
    (total : TransferTotal u)
    (extNone : ∀ n a pc, external u.mod_atom.val n a = .function pc → False)
    {World : Type} (runtime : Runtime World) :
    SplitCode runtime (replaceFunction p slot u) TT UU (chainsOf s hT ff runtime) where
  exports := exports_eq s.twinProgs hT hU
  funs := funs_eq s.twinProgs hT hU
  shared := shared s hT hU ff
  tRow := fun _ hc => chain_tRow s hT ff hc
  uRowAt := fun _ hc => chain_uRow s hT hU ff hc
  disjoint := fun _ _ hc hc' => chains_disjoint s hT ff hc hc'
  contract := by
    intro c hc
    obtain ⟨base, placed, placedU, eb, heb, b, hb, site, hs, rfl⟩ := hc
    exact (Classical.choice (site_chainOut s hT ff placed heb hb hs runtime)).contract
  rowsFail := by
    intro c hc
    obtain ⟨base, placed, placedU, eb, heb, b, hb, site, hs, rfl⟩ := hc
    exact (Classical.choice (site_chainOut s hT ff placed heb hb hs runtime)).rowsFail
  failOk := fun c tg hc hf => fail_ok s hT ff c tg hc hf
  liveReads := fun c hc => live_reads s hT ff total c hc
  liveExit := fun c hc => live_exit s hT ff fu total c hc
  liveFail := fun c tg hc hf => live_fail s hT ff fu total c tg hc hf
  entry := Entry.entry s hT hU ff extNone

theorem entry_eq (s : Setup p slot f g u) {external : FullMachine.Exports} {TT UU : FullSsa.Program}
    (hT : program (funIndex := none) (replaceFunction p slot g) external = some TT)
    (hU : program (funIndex := none) (replaceFunction p slot u) external = some UU)
    (call : BeamcProofs.Opt.FullPassSound.ExportedCall) : call.entry TT = call.entry UU := by
  unfold BeamcProofs.Opt.FullPassSound.ExportedCall.entry
  rw [exports_eq s.twinProgs hT hU]

/-- **`T ⊑ U`.** The split program is a resumable stage of the padded program. -/
theorem split_stage (s : Setup p slot f g u) {external : FullMachine.Exports} {TT UU : FullSsa.Program}
    (hT : program (funIndex := none) (replaceFunction p slot g) external = some TT)
    (hU : program (funIndex := none) (replaceFunction p slot u) external = some UU) (ff : FFacts f) (fu : FUses f)
    (total : ∀ h ∈ (replaceFunction p slot u).functions.val, TransferTotal h)
    (extNone : ∀ n a pc, external u.mod_atom.val n a = .function pc → False)
    {World : Type} (runtime : Runtime World) :
    BeamcProofs.Top.StageResumable runtime external none (replaceFunction p slot u) (replaceFunction p slot g) := by
  have code := splitCode s hT hU ff fu (total u (u_mem s)) extNone runtime
  refine ⟨UU, TT, programExt_of_program hU, programExt_of_program hT, ?_, ?_, ?_, ?_⟩
  · rw [(program_tables hT).1, (program_tables hU).1]
    rfl
  · rw [funs_eq s.twinProgs hT hU]
  · intro call
    rw [entry_eq s hT hU]
  · intro call process sU sT _ valid hs ht
    rw [entry_eq s hT hU, hs] at ht
    cases Option.some.inj ht
    intro safe
    exact ⟨splitHop code hU total (entry_ok s hT hU ff extNone) call process sU valid hs safe⟩

/-- **`split_wide_ops` is a resumable stage**: the program with the split function refines the
original program. -/
theorem wide_stage (s : Setup p slot f g u) {external : FullMachine.Exports} {S TT UU : FullSsa.Program}
    (hS : program (funIndex := none) p external = some S)
    (hT : program (funIndex := none) (replaceFunction p slot g) external = some TT)
    (hU : program (funIndex := none) (replaceFunction p slot u) external = some UU) (ff : FFacts f) (fu : FUses f)
    (total : ∀ h ∈ (replaceFunction p slot u).functions.val, TransferTotal h)
    (outside : LowerRtReductionLink.ExternalOutside external f.mod_atom.val)
    {World : Type} (runtime : Runtime World) :
    BeamcProofs.Top.StageResumable runtime external none p (replaceFunction p slot g) := by
  have umod : u.mod_atom = f.mod_atom := by rw [s.uShape]
  have extNone : ∀ n a pc, external u.mod_atom.val n a = .function pc → False :=
    fun n a pc h => outside n a pc (by rw [← umod]; exact h)
  obtain ⟨all, hsplit⟩ := s.split
  have shape := padded_shape hsplit s.uShape s.ulen fun b h1 h2 h3 =>
    ⟨(s.blocks b h1 h2 h3).2.1, (s.tri h1 h2 h3).padRows⟩
  exact (LowerRtResumable.erased_stage .heap runtime s.atSlot shape outside hS hU).trans
    (split_stage s hT hU ff fu total extNone runtime)

end BeamcProofs.Sim.SsaToMach.LowerRtSplitWide.Stage
