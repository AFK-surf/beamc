import BeamcProofs.RouteB.Checker.CertClosed

/-!
# `CERT-OPT`: a certified optimization is a resumable stage (LV, 12-12)

`StageResumable.of_certified` instantiated with the placement of a certified optimization
(`certLayout`, `certOwner`, `CertEntry`): the relocation facts of the unchanged functions are
proved (`cert_relocParts`), so a certified optimization is a resumable stage once every changed
function has an accepted certificate (`certs`, P1's L3 bridge) that relates callee entries
(`entryCert`).
-/

namespace BeamcProofs.RouteB.Checker.Placement

open Aeneas Aeneas.Std
open BeamcCore.Opt
open BeamcProofs.Spec FullMachine
open BeamcProofs.Opt.FullPassSound (PcLayout ExportedCall)
open BeamcProofs.Opt.Extracted.CoreToFullSsa (programExt)
open BeamcProofs.Opt.Extracted.CoreToFullSsa.Internal (moduleLayout)
open BeamcProofs.Refine.FrameLift (Owned)
open BeamcProofs.Top (StageResumable)

variable {World : Type}

theorem entry_relocated {A B : FullSsa.Program} {L : PcLayout} (exports : B.exports = L.exports A.exports)
    (call : ExportedCall) : call.entry B = (call.entry A).map L.point := by
  unfold ExportedCall.entry
  split
  · rw [exports]
    unfold PcLayout.exports
    cases A.exports call.modAtom call.funAtom call.args.length <;> rfl
  · rfl

/-- **`CERT-OPT` from the certificates of the changed functions.** -/
theorem cert_stage (runtime : Runtime World) {a b : ssa.SsaProgram} {external : Exports}
    {A B : FullSsa.Program} (parts : CertParts a b)
    (nonempty' : ∀ g ∈ b.functions.val, 0 < g.blocks.val.length) (ids : CertIds a)
    (ha : programExt (funIndex := none) a external = some A) (hb : programExt (funIndex := none) b external = some B)
    (externalOut : ∀ m n ar pc, external m n ar = .function pc → moduleLayout a m = [])
    {proc : Process World → Process World → Prop}
    (procIff : ∀ x y : Process World, proc x y ↔ { x with reds := 0 } = { y with reds := 0 })
    (certs : A.RuntimeLinked runtime → ∀ i, ¬ Unchanged a b i →
      FunCert runtime B A (certOwner a b) proc (CertEntry a b) i)
    (entryCert : ∀ (linked : A.RuntimeLinked runtime) {fg ff : Frame} {πg πf : Process World}
      (h : ¬ Unchanged a b (certOwner a b fg.point)), CertEntry a b fg ff → proc πg πf →
      ∃ x, RelI (certs linked _ h).C x (ff, πf) (fg, πg)) :
    StageResumable runtime external none a b := by
  obtain ⟨exports, funs, atoms⟩ := cert_tables parts ha hb externalOut
  refine StageResumable.of_certified ha hb atoms ?_ ?_ (fun i => ¬ Unchanged a b i) certs exports
    funs (fun i h => cert_relocParts parts nonempty' ids runtime ha hb externalOut (not_not.mp h))
    procIff entryCert ?_ ?_
  · rw [funs]
    exact BeamcProofs.Opt.FullPassSound.PcLayout.closure_signatures _ _
  · intro call
    rw [entry_relocated exports call]
    cases call.entry A <;> rfl
  · rintro fg ff - ⟨rfl, hs, hc, -⟩
    refine ⟨rfl, rfl, ?_, ?_⟩
    · intro h hh
      rw [hs] at hh
      cases hh
    · intro h e he
      rw [hc] at he
      cases he
  · intro call process s t _ hs ht
    rw [entry_relocated exports call, hs, Option.map_some] at ht
    cases ht
    refine ⟨rfl, rfl, rfl, ?_⟩
    unfold ExportedCall.entry at hs
    split at hs
    · split at hs
      · rename_i pc found
        cases hs
        exact (entries_points ha externalOut).exports _ _ _ _ found
      · cases hs
    · cases hs

end BeamcProofs.RouteB.Checker.Placement
