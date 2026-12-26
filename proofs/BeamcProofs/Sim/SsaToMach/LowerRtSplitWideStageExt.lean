/-
L1 Ext port: **`split_wide_ops` is a resumable stage on `programExt`.**

`SplitCodeExt` from its fields (`splitCodeExt`) gives the hop `T ⊑ U` (`StepExt.splitHop`), so the
program with the split function `g` is a resumable stage of the program with the padded function
`u`. `u` differs from the original `f` only in heap checks (`Pad.padded_shape`), so `U ⊑ S` is
`erased_stage_ext .heap`.
-/
import BeamcProofs.Sim.SsaToMach.LowerRtSplitWideReachExt
import BeamcProofs.Sim.SsaToMach.LowerRtSplitWideSharedExt
import BeamcProofs.Sim.SsaToMach.LowerRtResumableExt
import BeamcProofs.Sim.SsaToMach.LowerRtStripWaitNext

namespace BeamcProofs.Sim.SsaToMach.LowerRtSplitWide.StageExt

open Aeneas Aeneas.Std Result BeamcCore.Opt BeamcCore.LowerRt
open BeamcProofs.Spec BeamcProofs.Spec.FullSsa
open BeamcProofs.Opt.Extracted.CoreToFullSsa
open BeamcProofs.Opt.Extracted.Pipeline (replaceFunction)
open Outer Pad Rows3 Congr Twin Sites LinkCongr ProgramLevel Dispatch Step Chain Chains Code PointsExt

variable {p : ssa.SsaProgram} {sl : Usize} {f g u : ssa.SsaFunction}

section
variable {funIndex : Option BeamcProofs.Opt.Extracted.CoreToFullSsa.FunIndexTable} (s : Setup p sl f g u) {external : FullMachine.Exports} {TT UU : FullSsa.Program}
  (hT : programExt (replaceFunction p sl g) external funIndex = some TT)
  (hU : programExt (replaceFunction p sl u) external funIndex = some UU) (ff : FFacts f)
  (nh : ChainsExt.NoHandlerFail s) (hverify : ssa.verify.verify_code f = ok 0#u8)
  (hd : BeamcProofs.Ssa.HeaderOK f)
  (ids : BeamcProofs.Opt.FullPassSound.Gvn.FunctionIds (replaceFunction p sl u))
  (exportArity : ∀ m n a id, (programLink (funIndex := none) (replaceFunction p sl u)).exportId m n a = some id →
      id.val = u.id.val → a = f.param_types.val.length)
  (extNone : ∀ n a pc, external u.mod_atom.val n a = .function pc → False)
  {World : Type} (runtime : Runtime World)

include s hT hU ff nh hverify hd ids exportArity extNone in
/-- **The split code** on `programExt`. -/
theorem splitCodeExt :
    StepExt.SplitCodeExt runtime TT UU (ChainsExt.chainsOf s hT ff runtime) (In p sl u) (F f g) where
  exports := CodeExt.exports_eq s.twinProgs hT hU
  funs := CodeExt.funs_eq s.twinProgs hT hU
  shared := fun m pc h => SharedExt.shared s hT hU ff m pc h
  tRow := fun _ hc => ChainsExt.chain_tRow s hT ff nh hc
  uRowAt := fun _ hc => ChainsExt.chain_uRow s hT hU ff nh hc
  disjoint := fun _ _ hc hc' => CodeExt.chains_disjoint s hT ff hc hc'
  contract := by
    intro c hc
    obtain ⟨base, placed, placedU, eb, heb, b, hb, site, hs, rfl⟩ := hc
    exact (Classical.choice (ChainsExt.site_chainOut s hT ff placed heb hb hs runtime)).contract
  rowsFail := by
    intro c hc
    obtain ⟨base, placed, placedU, eb, heb, b, hb, site, hs, rfl⟩ := hc
    exact (Classical.choice (ChainsExt.site_chainOut s hT ff placed heb hb hs runtime)).rowsFail
  failOk := fun c tg hc hf => SharedExt.fail_ok s hT ff c tg hc hf
  freshF := fun _ hc => PointsExt.freshF s hT ff hc
  chainIn := fun _ hc => PointsExt.chainIn s hT ff hc
  failIn := fun _ _ hc hf => PointsExt.failIn s hT ff hc hf
  landOk := ReachExt.landOk_ok (s := s) (hT := hT) (ff := ff) (runtime := runtime) hU nh hverify extNone
  wideClean := fun _ hc => PointsExt.wideClean s hT ff hc
  entry := ReachExt.entry_ok (s := s) (hT := hT) (ff := ff) (runtime := runtime) hU nh hverify extNone
  inv := ReachExt.inv_ok (s := s) (hT := hT) (ff := ff) (runtime := runtime) hU nh hverify extNone
  rowOk := fun st b _ read => RowOkExt.rowOk s hverify hd ids hU st b read
  ef := EntryFitExt.ef s hU hd exportArity extNone
  ff := EntryFitExt.ff s hU hd ids

include s hT hU in
theorem entry_eq (call : BeamcProofs.Opt.FullPassSound.ExportedCall) : call.entry TT = call.entry UU := by
  unfold BeamcProofs.Opt.FullPassSound.ExportedCall.entry
  rw [CodeExt.exports_eq s.twinProgs hT hU]

include hU extNone in
/-- The entry of a local fun of `U` lies in no chain interior. -/
theorem local_safe {m i : Nat} {e : FullMachine.LocalFunEntry} (found : UU.funs m i = some e) :
    ∀ c, ChainsExt.chainsOf s hT ff runtime c → ¬ c.Interior ⟨m, e.pc⟩ := fun c hc hint =>
  (ReachExt.entries_good (s := s) (hT := hT) (ff := ff) (runtime := runtime) hU extNone).funs _ _ _ found
    ⟨c, hc, hint⟩

include hU extNone in
/-- An exported entry of `U` lies in no chain interior. -/
theorem entry_safe : ∀ c, ChainsExt.chainsOf s hT ff runtime c →
    ∀ (call : BeamcProofs.Opt.FullPassSound.ExportedCall) pt, call.entry UU = some pt → ¬ c.Interior pt := by
  intro c hc call pt h hint
  unfold BeamcProofs.Opt.FullPassSound.ExportedCall.entry at h
  split at h
  · split at h
    · rename_i pc found
      cases h
      exact (ReachExt.entries_good (s := s) (hT := hT) (ff := ff) (runtime := runtime) hU extNone).exports
        _ _ _ _ found ⟨c, hc, hint⟩
    all_goals cases h
  · cases h

include s hT hU ff nh hverify hd ids exportArity extNone in
/-- **`T ⊑ U`** on `programExt`. -/
theorem split_stage_ext :
    BeamcProofs.Top.StageEntered runtime external funIndex (replaceFunction p sl u) (replaceFunction p sl g) := by
  have code := splitCodeExt s hT hU ff nh hverify hd ids exportArity extNone runtime
  refine ⟨⟨UU, TT, hU, hT, ?_, ?_, ?_, ?_⟩, UU, TT, hU, hT, ?_, ?_⟩
  · have tU := hU
    have tT := hT
    rw [programExt_eq_with] at tU tT
    rw [(programWith_tables tT).1, (programWith_tables tU).1]
    rfl
  · rw [CodeExt.funs_eq s.twinProgs hT hU]
  · intro call
    rw [entry_eq s hT hU]
  · intro call process sU sT _ _ hs ht
    rw [entry_eq s hT hU, hs] at ht
    cases Option.some.inj ht
    intro safe
    exact ⟨StepExt.splitHop code sU process call.args
      (fun c hc => entry_safe s hT hU ff extNone runtime c hc call sU hs) safe⟩
  · rw [CodeExt.funs_eq s.twinProgs hT hU]
  · intro m i eU eT process args hs ht
    rw [CodeExt.funs_eq s.twinProgs hT hU, hs] at ht
    cases Option.some.inj ht
    intro safe
    exact ⟨StepExt.splitHop code ⟨m, eU.pc⟩ process args (local_safe s hT hU ff extNone runtime hs) safe⟩
end

/-- **`split_wide_ops` is a resumable stage on `programExt`**: the program with the split function
refines the original program. -/
theorem wide_stage_ext {funIndex : Option BeamcProofs.Opt.Extracted.CoreToFullSsa.FunIndexTable} (s : Setup p sl f g u) {external : FullMachine.Exports} {S TT UU : FullSsa.Program}
    (hS : programExt p external funIndex = some S)
    (hT : programExt (replaceFunction p sl g) external funIndex = some TT)
    (hU : programExt (replaceFunction p sl u) external funIndex = some UU) (ff : FFacts f)
    (nh : ChainsExt.NoHandlerFail s) (hverify : ssa.verify.verify_code f = ok 0#u8)
    (hd : BeamcProofs.Ssa.HeaderOK f)
    (ids : BeamcProofs.Opt.FullPassSound.Gvn.FunctionIds (replaceFunction p sl u))
    (exportArity : ∀ m n a id, (programLink (funIndex := none) (replaceFunction p sl u)).exportId m n a = some id →
      id.val = u.id.val → a = f.param_types.val.length)
    (outside : LowerRtReductionLink.ExternalOutside external f.mod_atom.val)
    {World : Type} (runtime : Runtime World) :
    BeamcProofs.Top.StageEntered runtime external funIndex p (replaceFunction p sl g) := by
  have umod : u.mod_atom = f.mod_atom := by rw [s.uShape]
  have extNone : ∀ n a pc, external u.mod_atom.val n a = .function pc → False :=
    fun n a pc h => outside n a pc (by rw [← umod]; exact h)
  obtain ⟨all, hsplit⟩ := s.split
  have shape := padded_shape hsplit s.uShape s.ulen fun b h1 h2 h3 =>
    ⟨(s.blocks b h1 h2 h3).2.1, (s.tri h1 h2 h3).padRows⟩
  exact (LowerRtResumable.erased_stage_ext .heap runtime s.atSlot shape outside hS hU
    ⟨LowerRtReductionLink.waitNextKept_strip_check (check := .heap) (atSlot := s.atSlot) hS,
      LowerRtReductionLink.waitNextKept_strip_check (check := .heap)
        (atSlot := LowerRtReductionLink.replacement_at s.atSlot u) hU⟩).trans
    (split_stage_ext s hT hU ff nh hverify hd ids exportArity extNone runtime)

end BeamcProofs.Sim.SsaToMach.LowerRtSplitWide.StageExt
