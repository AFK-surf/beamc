import BeamcProofs.Top.CutCtxOf
import BeamcProofs.Top.NoLiteralLeaCut
import BeamcProofs.RouteB.Checker.LitLeaves

/-! # LITS-IN of an accepted function (B3)

`LitLeaves.litsIn_of_check` leaves one premise, `linked`: `S` holds of every literal whose address the
function's code takes. `check_function_cut` refuses a function that takes any (`CUT_LITERAL_LEA`, 73), so on
an accepted one the premise holds of no literal and the arena of its accepted run has no `Literal` node, for
any `S` (`litsIn_of_accepts`). Whoever lifts 73 gives `linked` instead from `Top/LitAddr.lean`
(`litAddr_isSome` at `LeaLit`), which asks that each such literal's kinds be covered. -/

open Aeneas Aeneas.Std Result

namespace BeamcProofs.Top.LitsInCut

open BeamcCore.CertCheck
open BeamcProofs.Top.CutCtxOf
open BeamcProofs.RouteB.Checker.LitLeaves

/-- An accepted function's code takes no literal's address (refusal code 73). -/
theorem not_takesLit {low : BeamcCore.Mach.lower_rt.LowProgram} {target : BeamcCore.Opt.Target}
    {mach : BeamcCore.Mach.mach.PhysMachProgram} {certs : Slice BeamcCore.Opt.certfmt.Cert}
    {sigs : Slice (Std.U32 × Std.U32)} {g : Nat} {d : CutFnData}
    (hd : d.Accepts low target mach certs sigs g) (n : Std.U32) : ¬ TakesLit d.mf n := by
  rintro ⟨r, hm⟩
  obtain ⟨j, hj, e⟩ := List.getElem_of_mem hm
  exact BeamcProofs.Top.NoLiteralLeaCut.no_literal_lea_true hd.noLit j hj r n e

/-- **LITS-IN of an accepted function**: the arena its accepted `check_mach` run ends in, and every prefix of
it, has only literal addresses `S` holds of. -/
theorem litsIn_of_accepts {low : BeamcCore.Mach.lower_rt.LowProgram} {target : BeamcCore.Opt.Target}
    {mach : BeamcCore.Mach.mach.PhysMachProgram} {certs : Slice BeamcCore.Opt.certfmt.Cert}
    {sigs : Slice (Std.U32 × Std.U32)} {g : Nat} {d : CutFnData}
    (hd : d.Accepts low target mach certs sigs g) (S : Nat → Prop) :
    ∃ ar vals ar', certcheck_mach.path_check.check_mach ar d.lf.ssa vals d.segs d.cert d.abi =
        ok (opt_verify.VALID, ar') ∧
      ∀ a : BeamcCore.Opt.ssa_sym.sym.Arena, a.nodes.val <+: ar'.nodes.val →
        BeamcProofs.RouteB.Cut.Wexpand.LitsIn S a := by
  obtain ⟨ar, vals, ar', h, v, hv, hl⟩ := hd.checked
  exact ⟨ar, vals, ar', h, fun a pre =>
    litsIn_of_check hv hl (fun n hn => absurd hn (not_takesLit hd n)) pre⟩

end BeamcProofs.Top.LitsInCut
