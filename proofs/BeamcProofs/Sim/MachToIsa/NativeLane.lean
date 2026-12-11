/-
A quiet native run is a lane of native edges (B4).

A run of silent ISA steps through states where only the instruction edge leaves (no reduction
site, no runtime event, no final) and the ISA steps deterministically is a `Lane` of `EventEdge`s:
every native edge from such a state is that instruction, quiet, to the run's next state.
-/
import BeamcProofs.Sim.MachToIsa.EventTrace
import BeamcProofs.Sim.MachToIsa.QuietBlock
import BeamcProofs.Sim.MachToIsa.BlockHop

namespace BeamcProofs.Sim

open BeamcProofs.Spec
open BeamcProofs.Spec.Mach
open BeamcProofs.Top (Lane)

variable {World : Type} {I : LTS} {abi : EventABI I.St World} {runtime : Runtime World}
  {reds : RedsBackend I.St} {costs : Nat → Option Nat}

/-- Only the instruction edge leaves `s`, and the ISA steps deterministically there. -/
structure QuietPoint (I : LTS) (abi : EventABI I.St World) (reds : RedsBackend I.St)
    (costs : Nat → Option Nat) (s : I.St) : Prop where
  noSite : costs (reds.pc s) = none
  noBif : abi.bifAt s = none
  noGc : ∀ words t, ¬ abi.gcAt s words t
  noOther : ∀ event world next t, ¬ abi.otherEvent s event world next t
  noExit : ∀ exception, ¬ abi.exitAt s exception
  noReturn : ∀ value, ¬ abi.returnAt s value
  det : ∀ e₁ e₂ u₁ u₂, I.step s e₁ u₁ → I.step s e₂ u₂ → u₁ = u₂

/-- Every native edge from a quiet point is its (silent) instruction step, keeping the world. -/
theorem QuietPoint.edge {s : I.St} (quiet : QuietPoint I abi reds costs s) {world : World}
    {out : Trace} {v : EventState I.St World}
    (stepped : EventEdge I abi runtime reds costs ⟨s, world⟩ out v) :
    out = [] ∧ v.world = world ∧ I.step s none v.cpu := by
  cases stepped with
  | instruction _ step => exact ⟨rfl, rfl, step⟩
  | reduction site _ => rw [quiet.noSite] at site; cases site
  | «bif» at_ _ _ _ => rw [quiet.noBif] at at_; cases at_
  | gc at_ => exact absurd at_ (quiet.noGc _ _)
  | observable _ at_ => exact absurd at_ (quiet.noOther _ _ _ _)

theorem QuietPoint.not_final {s : I.St} (quiet : QuietPoint I abi reds costs s) {world : World}
    {out : Trace} {final : Final} : ¬ EventFinal abi ⟨s, world⟩ out final := by
  intro ended
  cases ended with
  | exited at_ => exact quiet.noExit _ at_
  | returned at_ => exact quiet.noReturn _ at_

/-- **A quiet run is a lane**: `n` silent steps from `s` to `t`, every state of the run before `t`
a quiet point, are `n` forced quiet native edges, the world unchanged. -/
theorem lane_of_silent {n : Nat} {s t : I.St} (run : SilentN I n s t)
    (quiet : ∀ u, Star I s [] u → ∀ j, SilentN I (j + 1) u t → QuietPoint I abi reds costs u)
    (world : World) :
    Lane (EventEdge I abi runtime reds costs) (EventFinal abi) n ⟨s, world⟩ ⟨t, world⟩ := by
  induction run with
  | zero u => exact .zero _
  | @succ k u u' t first rest ih =>
    have here : QuietPoint I abi reds costs u := quiet u (.refl u) k (.succ first rest)
    refine .succ (fun _ _ => here.not_final) (fun _ _ stepped => (here.edge stepped).1) ?_
    intro out v stepped
    obtain ⟨_, sameWorld, step⟩ := here.edge stepped
    have same : v.cpu = u' := here.det _ _ _ _ step first
    obtain ⟨cpu, w⟩ := v
    simp only at sameWorld same
    subst sameWorld same
    exact ih fun x reach j more => quiet x (by simpa using Star.step first reach) j more

open BeamcProofs.Top (BlockExit RelSeg) in
/-- **A block from a quiet run.** `n + 1` silent native steps from `x` to `x'`, every state before
`x'` a quiet point, matched by `k ≥ 1` middle steps from `m` to `m'` with nothing owed, and `x'` a
block start of `m'`: the first `n` steps are the lane, the state before `x'` is the exit. -/
theorem exit_of_run {M : Type} {midEdge : M → Trace → M → Prop}
    {midEnds : M → Trace → Final → Prop} {Block : EventState I.St World → M → Trace → Prop}
    {n k : Nat} {x x' : I.St} {m m' : M} {trace : Trace} (run : SilentN I (n + 1) x x')
    (quiet : ∀ u, Star I x [] u → ∀ j, SilentN I (j + 1) u x' → QuietPoint I abi reds costs u)
    (pos : 0 < k) (path : RelSeg midEdge m k trace m')
    (erased : BeamcProofs.Opt.FullPassSound.eraseRuntimeEvents trace = [])
    (world : World) (block : Block ⟨x', world⟩ m' []) :
    ∃ u, Lane (EventEdge I abi runtime reds costs) (EventFinal abi) n ⟨x, world⟩ u ∧
      BlockExit (EventEdge I abi runtime reds costs) (EventFinal abi) midEdge midEnds Block m [] u := by
  obtain ⟨u, init, last⟩ := run.split_last
  have here : QuietPoint I abi reds costs u := quiet u init.star 0 (.succ last (.zero x'))
  refine ⟨⟨u, world⟩, lane_of_silent init (fun v reach j more => quiet v reach (j + 1)
    (more.snoc last)) world, ⟨fun {out v} stepped => ?_, fun ended => absurd ended here.not_final⟩⟩
  obtain ⟨silent, sameWorld, step⟩ := here.edge stepped
  have same : v.cpu = x' := here.det _ _ _ _ step last
  obtain ⟨cpu, w⟩ := v
  simp only at sameWorld same
  subst sameWorld same silent
  exact ⟨k, trace, m', [], pos, path, block, by
    simp only [List.append_nil, erased]
    rfl⟩

end BeamcProofs.Sim
