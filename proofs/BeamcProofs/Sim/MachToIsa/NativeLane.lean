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

/-- `n` silent steps from `s` to `t`, each from a quiet point. -/
inductive QuietN (I : LTS) (abi : EventABI I.St World) (reds : RedsBackend I.St)
    (costs : Nat → Option Nat) : Nat → I.St → I.St → Prop where
  | zero (s : I.St) : QuietN I abi reds costs 0 s s
  | succ {n : Nat} {s s' t : I.St} : QuietPoint I abi reds costs s → I.step s none s' →
      QuietN I abi reds costs n s' t → QuietN I abi reds costs (n + 1) s t

/-- **A quiet run is a lane**: `n` forced quiet native edges, the world unchanged. -/
theorem lane_of_quiet {n : Nat} {s t : I.St} (run : QuietN I abi reds costs n s t)
    (world : World) :
    Lane (EventEdge I abi runtime reds costs) (EventFinal abi) n ⟨s, world⟩ ⟨t, world⟩ := by
  induction run with
  | zero u => exact .zero _
  | @succ k u u' t here first rest ih =>
    refine .succ (fun _ _ => here.not_final) (fun _ _ stepped => (here.edge stepped).1) ?_
      ⟨[], ⟨u', world⟩, .instruction here.noSite first⟩
    intro out v stepped
    obtain ⟨_, sameWorld, step⟩ := here.edge stepped
    have same : v.cpu = u' := here.det _ _ _ _ step first
    obtain ⟨cpu, w⟩ := v
    simp only at sameWorld same
    subst sameWorld same
    exact ih

open BeamcProofs.Top (BlockExit RelSeg) in
/-- **A block from a quiet run.** A quiet run of `n` steps from `x` to `u`, then one step from the
quiet point `u` to `x'`, matched by `k ≥ 1` middle steps from `m` to `m'` with nothing owed, and
`x'` a block start of `m'`: the run is the lane, `u` the exit. -/
theorem exit_of_quiet {M : Type} {midEdge : M → Trace → M → Prop}
    {midEnds : M → Trace → Final → Prop} {halt : EventState I.St World → Prop} {stuck : EventState I.St World → M → Prop}
    {Block : EventState I.St World → M → Trace → Prop}
    {n k : Nat} {x u x' : I.St} {m m' : M} {trace : Trace} (run : QuietN I abi reds costs n x u)
    (here : QuietPoint I abi reds costs u) (last : I.step u none x')
    (pos : 0 < k) (path : RelSeg midEdge m k trace m')
    (erased : BeamcProofs.Opt.FullPassSound.eraseRuntimeEvents trace = [])
    (world : World) (block : Block ⟨x', world⟩ m' []) :
    Lane (EventEdge I abi runtime reds costs) (EventFinal abi) n ⟨x, world⟩ ⟨u, world⟩ ∧
      BlockExit (EventEdge I abi runtime reds costs) (EventFinal abi) halt midEdge midEnds stuck Block m
        [] ⟨u, world⟩ := by
  refine ⟨lane_of_quiet run world,
    ⟨fun {out v} stepped => ?_, fun ended => absurd ended here.not_final,
    .inl (.inl ⟨[], ⟨x', world⟩, .instruction here.noSite last⟩)⟩⟩
  obtain ⟨silent, sameWorld, step⟩ := here.edge stepped
  have same : v.cpu = x' := here.det _ _ _ _ step last
  obtain ⟨cpu, w⟩ := v
  simp only at sameWorld same
  subst sameWorld same silent
  exact ⟨k, trace, m', [], pos, path, block, by
    simp only [List.append_nil, erased]
    rfl⟩

/-- A forced quiet step in front of a lane (any machine). -/
theorem lane_quietCons_gen {World : Type} {I : LTS} {abi : EventABI I.St World}
    {runtime : Runtime World} {reds : RedsBackend I.St} {costs : Nat → Option Nat}
    {n : Nat} {s s' : I.St} {u : EventState I.St World} {world : World}
    (here : QuietPoint I abi reds costs s) (first : I.step s none s')
    (rest : Lane (EventEdge I abi runtime reds costs) (EventFinal abi) n ⟨s', world⟩ u) :
    Lane (EventEdge I abi runtime reds costs) (EventFinal abi) (n + 1) ⟨s, world⟩ u := by
  refine .succ (fun _ _ => here.not_final) (fun _ _ stepped => (here.edge stepped).1) ?_
    ⟨[], ⟨s', world⟩, .instruction here.noSite first⟩
  intro out v stepped
  obtain ⟨_, sameWorld, step⟩ := here.edge stepped
  have same : v.cpu = s' := here.det _ _ _ _ step first
  obtain ⟨cpu, w⟩ := v
  simp only at sameWorld same
  subst sameWorld same
  exact rest

/-- A quiet run, then one more quiet step, in front of a lane (any machine). -/
theorem lane_append_quiet_gen {World : Type} {I : LTS} {abi : EventABI I.St World}
    {runtime : Runtime World} {reds : RedsBackend I.St} {costs : Nat → Option Nat}
    {n : Nat} {u y : I.St} {v : EventState I.St World} {w : World}
    (qu : QuietPoint I abi reds costs u) (last : I.step u none y)
    (lane : Lane (EventEdge I abi runtime reds costs) (EventFinal abi) n ⟨y, w⟩ v) :
    ∀ {k : Nat} {x : I.St}, QuietN I abi reds costs k x u →
      Lane (EventEdge I abi runtime reds costs) (EventFinal abi) (k + 1 + n) ⟨x, w⟩ v
  | _, _, .zero _ => by
    have := lane_quietCons_gen (runtime := runtime) qu last lane
    rwa [show 0 + 1 + n = n + 1 by omega]
  | _, _, .succ (n := k') here st rest => by
    have := lane_quietCons_gen (runtime := runtime) here st (lane_append_quiet_gen qu last lane rest)
    rwa [show k' + 1 + 1 + n = k' + 1 + n + 1 by omega]

end BeamcProofs.Sim
