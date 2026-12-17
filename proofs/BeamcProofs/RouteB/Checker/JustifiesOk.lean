import BeamcProofs.RouteB.Checker.JustifiesFrame
import BeamcProofs.RouteB.Checker.GrowWords

/-!
# `JUSTIFIES-OK` outside `Derive` (B3)

The decision check keeps the run invariant `Ok`, accepted or rejected: `justifies` extends the arena
by machine-word nodes only (`wordGrow_justifies`, `JustifiesFrame.lean`), and `Ok` carries over such
a growth (`Ok.growWords`, `GrowWords.lean`) given that the arena after the call has its machine
children earlier (`KidsIn`) and is well formed (`ArenaWF`); both hold of every prefix of the final
arena (`arena_facts_ok`). The `Derive` case is the frame of `derive_decision`, a hypothesis here.
-/

namespace BeamcProofs.RouteB.Cut.Word

open Aeneas Aeneas.Std Result
open BeamcCore.CertCheck
open BeamcProofs.RouteB.Checker.JustifiesFrame (GTW FrW wordGrow_justifies)

/-- **`JUSTIFIES-OK` outside `Derive`**: `justifies` keeps `Ok` whatever it returns. -/
theorem justOk_of
    (hD : ∀ ar ps px step first count cond holds work,
      GTW ar (certcheck_mach.path_check.derive_decision ar ps px step first count cond holds work)
        (fun x => x.2.1))
    {f : BeamcCore.Opt.ssa.SsaFunction} {V : BeamcProofs.SsaSym.Env}
    {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena} {ps : certcheck_mach.path_check.P}
    {px : certfmt.PathExt} {d : certfmt.Decision} {node : Std.U32} {holds b : Bool} {w w' : Std.U64}
    (h : certcheck_mach.path_check.justifies ar ps px d node holds w = ok (b, ar', w'))
    (kids : KidsIn ar') (wf : ArenaWF ar') (hok : Ok f V ar ps) : Ok f V ar' ps := by
  have fr : FrW ar ar' := wordGrow_justifies hD h
  exact Ok.growWords ⟨fr.1.1, fr.2⟩ kids wf hok

/-- The `justOk` / `justOkF` hypotheses of `OkStepSrc` (accepting and rejecting), discharged outside
`Derive`. -/
theorem justOk_forall
    (hD : ∀ ar ps px step first count cond holds work,
      GTW ar (certcheck_mach.path_check.derive_decision ar ps px step first count cond holds work)
        (fun x => x.2.1))
    {f : BeamcCore.Opt.ssa.SsaFunction} {V : BeamcProofs.SsaSym.Env} (b : Bool) :
    ∀ (ar : BeamcCore.Opt.ssa_sym.sym.Arena) ps px d (node : Std.U32) (holds : Bool) w ar' w',
      certcheck_mach.path_check.justifies ar ps px d node holds w = ok (b, ar', w') →
      ar'.overflow = false → KidsIn ar' → ArenaWF ar' → Ok f V ar ps → Ok f V ar' ps :=
  fun _ _ _ _ _ _ _ _ _ h _ k wf o => justOk_of hD h k wf o

end BeamcProofs.RouteB.Cut.Word
