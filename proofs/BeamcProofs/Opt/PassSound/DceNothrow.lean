/- Reuse the extracted exception-freedom proof at the DCE validation boundary. -/
import BeamcProofs.Opt.PassSound.Dce
import BeamcProofs.Opt.NothrowSound

namespace BeamcProofs.Opt.PassSound

open Aeneas Aeneas.Std
open BeamcCore.Opt
open Spec
open Spec.Mach (ForwardSim ssaLTS)
open Sim.SsaToMach (Point codeAt eval operands ofInstr)

/-- A candidate may have a dead write or an uncaught exception, with neither
control flow nor externally observable effects. The extracted instruction
must correspond to the reference effect to rule out the exception case. -/
structure PureCandidate (p : Ssa.Program) (keep : Nat → Prop) (i : Ssa.Instr)
    (f : ssa.SsaFunction) (src : ssa.SsaInstr) : Prop where
  effects : ∀ env,
    eval env (.run (ofInstr p.primSem i)) = .ok .stuck ∨
    (∃ ds vs, eval env (.run (ofInstr p.primSem i)) = .ok (.write ds vs) ∧ ∀ d ∈ ds, ¬ keep d) ∨
    (∃ cls v, eval env (.run (ofInstr p.primSem i)) = .ok (.raise cls v))
  projects : mach.instr_nothrow_local f src = .ok true → ∀ env cls v,
    eval env (.run (ofInstr p.primSem i)) ≠ .ok (.raise cls v)

theorem PureCandidate.deadEffect {p keep i f src} (h : PureCandidate p keep i f src)
    (hnt : mach.instr_nothrow_local f src = .ok true) : DeadEffect keep p i := by
  intro env
  rcases h.effects env with hs | hw | ⟨cls, v, he⟩
  · exact .inl hs
  · exact .inr hw
  · exact (h.projects hnt env cls v he).elim

/-- The local check for a non-call instruction follows from the function-table
fixpoint soundness theorem applied to the actual extracted checker result. -/
theorem deadEffect_from_nothrow {T : Type} (inst : mach.FuncTable T) (fs : T)
    (fns : List ssa.SsaFunction) (htab : NothrowProofs.Table inst fs fns)
    (sums : List mach.NothrowSummary) (hlen : sums.length = fns.length)
    (hsum : ∀ j (hj : j < fns.length), mach.nothrow_summary fns[j] = .ok (sums[j]'(by omega)))
    (hsmall : fns.length < Usize.max) (nt : alloc.vec.Vec Bool)
    (hnt : mach.compute_nothrow_in inst fs = .ok nt)
    (fid : Nat) (hf : fid < fns.length) (hok : nt.val.getD fid false = true)
    (blk : ssa.SsaBlock) (hblk : blk ∈ fns[fid].blocks.val)
    (src : ssa.SsaInstr) (hsrc : src ∈ blk.instrs.val) (hnc : ∀ d c a b, src ≠ .CallDirect d c a b)
    {p keep i} (candidate : PureCandidate p keep i fns[fid] src) : DeadEffect keep p i :=
  candidate.deadEffect (NothrowProofs.compute_nothrow_sound_local inst fs fns htab sums hlen hsum
    hsmall nt hnt fid hf hok blk hblk src hsrc hnc)

end BeamcProofs.Opt.PassSound
