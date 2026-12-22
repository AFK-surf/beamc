import BeamcProofs.CertCheck.SameRequest
import BeamcProofs.RouteB.Checker.Rule6Args

/-!
# The source's arguments are what the machine's argument words represent (SAME-REQUEST; LV)

`BifReturn.callBif_both`'s premise `same`. An accepted pair says that each argument node of the barrier
represents the source's operand (`Rule6Args.BarArgsDenote`), and the barrier's argument nodes hold the machine's
argument words (`words`, from the producer's step: argument `j` is the leaf of the register the call reads it from).
A builtin's operands are `Term`s, so the source's argument list is the one the words represent.
-/

open Aeneas Aeneas.Std Result

namespace BeamcProofs.CertCheck.SameArgs

open BeamcProofs.Spec FullMachine FullSsa
open BeamcProofs.Sim
open BeamcProofs.Sim.MachEv (ArgsRepr)
open BeamcProofs.SsaSym (valLane)
open BeamcProofs.SsaSym.W
open BeamcProofs.RouteB.Cut.Word (WexpandSound)
open BeamcProofs.RouteB.Checker.Rule6Args (BarArgsDenote)
open BeamcProofs.Opt.Extracted.CoreToFullSsa (slot operand)

/-- The values a list of operands reads, one by one. -/
theorem reads_at {entry : List BeamcCore.Opt.ssa.ValId} {regs : RegFile} :
    ∀ {us : List BeamcCore.Opt.ssa.ValId} {vs : List FullVal},
      (us.map (operand entry)).mapM (Operand.read regs) = some vs →
      vs.length = us.length ∧ ∀ i (hi : i < us.length) (hv : i < vs.length), regs (slot entry us[i]) = some vs[i]
  | [], vs, h => by
    simp at h
    subst h
    exact ⟨rfl, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  | u :: us, vs, h => by
    simp only [List.map_cons, List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨v, hv, vs', hvs, rfl⟩ := h
    obtain ⟨hl, hall⟩ := reads_at hvs
    refine ⟨by simp [hl], fun i hi hv' => ?_⟩
    cases i with
    | zero => exact hv
    | succ i => exact hall i (by simpa using hi) (by simpa using hv')

/-- **`same`, from an accepted pair.** `words`: the barrier's argument nodes hold the row's argument words. -/
theorem same_of_args {V : BeamcProofs.SsaSym.Env} {ar : BeamcCore.Opt.ssa_sym.sym.Arena}
    {ls : certcheck_word.Lits} {alive : Slice Std.U32} {ep : Std.U32} {entry : List BeamcCore.Opt.ssa.ValId}
    {regs : RegFile} {us : List BeamcCore.Opt.ssa.ValId} {args : List Std.U32}
    (den : BarArgsDenote V ar ls alive ep entry regs us args) {Ew : WEnv} {ρ : Nat → BitVec 64}
    (sound : WexpandSound V Ew ρ ar ls alive ep) (live : ∀ u ∈ alive.val, Ew.live u.val)
    {vs : List FullVal} (reads : (us.map (operand entry)).mapM (Operand.read regs) = some vs)
    (lanes : ∀ v ∈ vs, valLane v = .Term) {argWord : Nat → BitVec 64}
    (words : ∀ j (hj : j < args.length), ρ args[j].val = argWord j) :
    ArgsRepr Ew.view ((List.range args.length).map argWord) vs := by
  obtain ⟨hlen, hall⟩ := den
  obtain ⟨hvl, hr⟩ := reads_at reads
  unfold ArgsRepr
  rw [List.forall₂_iff_get]
  refine ⟨by simp; omega, fun i h1 h2 => ?_⟩
  have ha : i < args.length := by simpa using h1
  have hu : i < us.length := by omega
  obtain ⟨-, -, hw⟩ := hall i hu ha
  have h := hw Ew ρ sound live vs[i] (hr i hu h2)
  rw [lanes _ (List.getElem_mem h2), words i ha] at h
  simpa using h

end BeamcProofs.CertCheck.SameArgs
