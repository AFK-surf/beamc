import BeamcProofs.CertCheck.CutInv

open Aeneas Std Result
open BeamcCore.CertCheck
open BeamcProofs.Spec (FullVal)
open BeamcProofs.FullSsa (State)

namespace BeamcProofs.CertCheck.CutWalk

variable {World : Type}

/-- Derives `NonLeftTvr` from `SrcPart`: the `SrcLeft` branch contradicts `¬ AtLeftTerm X σs`
immediately, and the `SrcSync` branch applies `termValRegs_of_envDenote`. -/
theorem nonLeftTvr_of_srcPart {X : CutCtx World} {c : Nat} {σs : State World} {pi ci : Std.Usize}
    {ar0 ar : BeamcCore.Opt.ssa_sym.sym.Arena} {w0 : Std.U64}
    {st : certcheck_mach.MState} {psT : certcheck_mach.path_check.P}
    {vn : Nat → Option (BeamcCore.Opt.ssa.ValType × FullVal)}
    {pw : BeamcProofs.CertCheck.PendPin.Rets} {ep : Nat} {rv : Std.U32 → FullVal → Prop}
    (hk : SrcPart X c σs pi ci ar0 w0 psT vn pw ep rv)
    {arS0 : BeamcCore.Opt.ssa_sym.sym.Arena} {psS0 : certcheck_mach.path_check.P} {wS0 : Std.U64}
    (hs0 : SrcStart X pi ci ar0 w0 arS0 psS0 wS0)
    (htie : ∀ b k arS psS (Es : BeamcProofs.SsaSym.Env) (σp : State World),
      Lag X pi (cutBlock X c) arS0 psS0 wS0 b k arS psS σs σp →
      SrcSync X pi (cutBlock X c) arS0 psS0 wS0 b k arS psS →
      psS.next_pair.val = psT.bars.val.length →
      ar.nodes.val <+: arS.nodes.val ∧ TermsInEnv X pi ar st psS ∧ σp = σs) :
    NonLeftTvr X pi ar st vn σs := by
  intro hnl
  rcases hk arS0 psS0 wS0 hs0 with
    ⟨b, k, arS, psS, Es, σp, lag, sy, hnp, -, -, env, -, -, -, ⟨link, vin⟩, hnd, -, -, -, -⟩ |
    ⟨_, bu, sb, _, _, _, _, _, _, _, _, _, _, hsb, ⟨_, hterm, _⟩,
      _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hpc, _⟩
  · obtain ⟨pre, tie, rfl⟩ := htie b k arS psS Es σp lag sy hnp
    exact termValRegs_of_envDenote pre tie env fun w v x hwS hvn => by
      rcases link w.val .Term x (vin w.val _ hvn) hvn with hd | hdead
      · exact hd
      · exact absurd hwS ((hnd w.val .Term x hdead hvn).2 v)
  · exact (hnl ⟨bu.val, sb, hsb, hterm, hpc⟩).elim

end BeamcProofs.CertCheck.CutWalk
