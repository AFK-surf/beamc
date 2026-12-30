import BeamcProofs.RouteB.Checker.ApplyUnwrapRow

/-!
# A closure call's row in the unwrapped form (`APPLY-VIA-CALLFUN-MACH`)

`RowSem.applyFun` has the same arms as `callFun`, with an export fun of the call's arity reading `resolveUnwrapped` of
`erlang:apply/2,3` or the call itself. `funUnwrap` puts every arm into `Unwrapped`, so the closure-call consumers reuse
`ApplyUnwrapRow.run` and the `resolveUnwrapped` lemmas:

* `resolveUnwrapped_of_applyFun`: from `RowSem.holds ... (.applyFun exportOf)`, `resolveUnwrapped` of `funUnwrap`;
* `funUnwrap_shown`: the values passed on by `funUnwrap` are represented where `fv` and `vals` are;
* `FunStep`, `funStep_unwrapped`: the source's `callFun` step is one charge, erased events (`evFunCall` and any
  unwrapping events), and `ApplyUnwrapRow.run` of `funUnwrap`.
-/

namespace BeamcProofs.RouteB.Checker.ApplyFunRow

open BeamcProofs.CertCheck.WorldAhead (argsRepr_functional)
open BeamcProofs.RouteB.Checker.ApplyUnwrapRow
open BeamcProofs.Sim
open BeamcProofs.Sim.MachEv (heapView ArgsRepr xWord)
open BeamcProofs.Spec FullMachine

variable {World : Type}

/-- Every arm of `callFun` / `RowSem.applyFun`, put in `Unwrapped` so consumers share `ApplyUnwrapRow.run`. -/
def funUnwrap (isApply : Nat → Nat → Nat → Bool) (fv : FullVal) (vals : List FullVal) : Unwrapped :=
  match fv with
  | .fn (.local m index arity) caps => .localFun fv m index arity caps vals [] 0
  | .fn (.exported m f arity) _ =>
    if arity = vals.length then unwrapApplyBy isApply m f vals
    else .raise ⟨.error, .tuple [.atom atomBadarity, .tuple [fv, vals.foldr FullVal.cons .nil]], .nil⟩ [] 0
  | .fn (.legacy _) _ => .raise (legacyFunExc fv) [] 0
  | _ => .raise ⟨.error, .tuple [.atom atomBadfun, fv], .nil⟩ [] 0

/-- **The row of a closure call, in the unwrapped form.** A legacy fun is ruled out by `FullRepr.not_legacy`. -/
theorem resolveUnwrapped_of_applyFun {arch : MachEv.Arch} {abi : MachEv.Abi} {prog : MachEv.Prog}
    {runtime : Runtime World} {exportOf : Nat → Nat → Nat → Option (BitVec 64)}
    {s s' : MachEv.State World} {tr : Trace} {w₁ : World}
    (h : MachEv.RowSem.holds arch abi prog runtime (.applyFun exportOf) s tr w₁ s')
    {fv : FullVal} {vals : List FullVal}
    (rf : FullRepr (heapView arch prog s) (arch.arg s.m 1) fv)
    (arity : (arch.arg s.m 2).toNat = vals.length)
    (repr : ArgsRepr (heapView arch prog s) ((List.range vals.length).map (fun i => xWord abi s i)) vals) :
    MachEv.resolveUnwrapped arch abi prog runtime exportOf s tr w₁ s' (funUnwrap prog.isApply fv vals) := by
  simp only [MachEv.RowSem.holds] at h
  obtain ⟨fv', vals', rf', arity', -, repr', h⟩ := h
  obtain rfl : fv = fv' := FullRepr.functional rf rf'
  have hlen : vals.length = vals'.length := arity.symm.trans arity'
  have hrepr : ArgsRepr (heapView arch prog s) ((List.range vals'.length).map (fun i => xWord abi s i)) vals := by
    rwa [← hlen]
  obtain rfl : vals = vals' := argsRepr_functional hrepr repr'
  cases fv with
  | fn target caps =>
    cases target with
    | «local» m index ar =>
      simpa only [funUnwrap, MachEv.resolveUnwrapped] using h
    | exported m f ar =>
      simp only [funUnwrap]
      by_cases he : ar = vals.length
      · simp only [if_pos he] at h ⊢
        exact h.2
      · simp only [if_neg he] at h ⊢
        exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩
    | legacy _ => exact absurd h False.elim
  | nil | int _ | floatBits _ | atom _ | cons _ _ | tuple _ | bitstring _ | map _
  | record _ _ _ _ | pid _ | port _ | ref _ | matchCtx _ | rawStacktrace _ _ | i64 _ | f64 _ | bool _ =>
    simpa only [funUnwrap, MachEv.resolveUnwrapped] using h

/-- **The values passed on by `funUnwrap` are represented where `fv` and `vals` are.** -/
theorem funUnwrap_shown {h : HeapView} (isApply : Nat → Nat → Nat → Bool) {fv : FullVal} {vals : List FullVal}
    (hf : Shown h fv) (hvs : ∀ x ∈ vals, Shown h x) : UnwrapShown h (funUnwrap isApply fv vals) := by
  cases fv with
  | fn target caps =>
    cases target with
    | «local» _ _ _ => exact ⟨rfl, hf, hvs⟩
    | exported m f ar =>
      simp only [funUnwrap]
      split
      · exact unwrapped_shown isApply m f hvs
      · exact True.intro
    | legacy _ => exact True.intro
  | nil | int _ | floatBits _ | atom _ | cons _ _ | tuple _ | bitstring _ | map _
  | record _ _ _ _ | pid _ | port _ | ref _ | matchCtx _ | rawStacktrace _ _ | i64 _ | f64 _ | bool _ =>
    exact True.intro

/-- **The source's step is a closure call** of `fv` on `vs` in `mode`. -/
def FunStep (X : BeamcProofs.CertCheck.CutWalk.CutCtx World) (σ : State World) (fv : FullVal) (vs : List FullVal)
    (mode : CallMode) : Prop :=
  FullSsa.step X.runtime X.code σ = callFun X.runtime X.code.exports X.code.funs σ fv vs mode

/-- **The source's step at a closure call** (excluding `.legacy`, which no machine word represents): one charge,
events that are erased (`evFunCall` and any unwrapping events), and `ApplyUnwrapRow.run` of `funUnwrap`. -/
theorem funStep_unwrapped {X : BeamcProofs.CertCheck.CutWalk.CutCtx World} {σ : State World} {fv : FullVal}
    {vs : List FullVal} {mode : CallMode} (step : FunStep X σ fv vs mode)
    (notLegacy : ∀ e caps, fv ≠ .fn (.legacy e) caps) :
    ∃ trs, BeamcProofs.Opt.FullPassSound.eraseInternalEvents trs = [] ∧
      FullSsa.step X.runtime X.code σ =
        (run X.runtime X.code.exports X.code.funs (σ.charge X.runtime 1).2 mode
          (funUnwrap X.runtime.isApply fv vs)).prepend trs := by
  have heq : FullSsa.step X.runtime X.code σ = callFun X.runtime X.code.exports X.code.funs σ fv vs mode := step
  cases fv with
  | fn target caps =>
    cases target with
    | «local» m index ar =>
      refine ⟨(σ.charge X.runtime 1).1 ++ [.evFunCall (.local m index ar) vs], ?_, ?_⟩
      · rw [BeamcProofs.Opt.FullPassSound.eraseInternalEvents_append, BeamcProofs.CertCheck.TailVals.charge_erase σ 1]
        rfl
      · rw [heq, callFun, funUnwrap]
        dsimp only [run, enterLocalFun]
        by_cases he : vs.length ≠ ar
        · simp only [if_pos he]
          cases (σ.charge X.runtime 1).2.raise _ <;> simp only [TracedStep.prepend, List.append_assoc]
        · push_neg at he
          subst he
          simp only [if_neg (show ¬vs.length ≠ vs.length by simp)]
          cases hfe : X.code.funs m index with
          | none =>
            cases (σ.charge X.runtime 1).2.raise _ <;> simp only [TracedStep.prepend, List.append_assoc]
          | some entry =>
            by_cases hs : entry.signature = ⟨vs.length, caps.length⟩
            · simp only [if_pos hs]
              cases enterCall (σ.charge X.runtime 1).2 ⟨m, entry.pc⟩ (vs ++ caps) mode <;>
                simp only [TracedStep.prepend, List.append_assoc]
            · simp only [if_neg hs]
              cases (σ.charge X.runtime 1).2.raise _ <;> simp only [TracedStep.prepend, List.append_assoc]
    | exported m f ar =>
      by_cases he : ar = vs.length
      · subst he
        refine ⟨(σ.charge X.runtime 1).1 ++ ([.evFunCall (.exported m f vs.length) vs] ++
            (unwrapApply X.runtime m f vs).events), ?_, ?_⟩
        · rw [BeamcProofs.Opt.FullPassSound.eraseInternalEvents_append,
            BeamcProofs.Opt.FullPassSound.eraseInternalEvents_append,
            BeamcProofs.CertCheck.TailVals.charge_erase σ 1,
            erase_unwrap (unwrapApply_events X.runtime m f vs)]
          rfl
        · rw [heq, callFun, funUnwrap]
          dsimp only
          rw [ite_eq_left rfl, ite_eq_left rfl, invokeExport_unwrapped]
          change _ = (run X.runtime X.code.exports X.code.funs (σ.charge X.runtime 1).2 mode
              (unwrapApply X.runtime m f vs)).prepend _
          cases run X.runtime X.code.exports X.code.funs (σ.charge X.runtime 1).2 mode
              (unwrapApply X.runtime m f vs) <;>
            simp only [TracedStep.prepend, List.append_assoc]
      · refine ⟨(σ.charge X.runtime 1).1 ++ [.evFunCall (.exported m f ar) vs], ?_, ?_⟩
        · rw [BeamcProofs.Opt.FullPassSound.eraseInternalEvents_append,
            BeamcProofs.CertCheck.TailVals.charge_erase σ 1]
          rfl
        · rw [heq, callFun, funUnwrap]
          dsimp only [run]
          simp only [ite_eq_right he, ite_eq_right (Ne.symm he)]
          cases (σ.charge X.runtime 1).2.raise _ <;> simp only [TracedStep.prepend, List.append_assoc]
    | legacy e => exact absurd rfl (notLegacy e caps)
  | nil | int _ | floatBits _ | atom _ | cons _ _ | tuple _ | bitstring _ | map _
  | record _ _ _ _ | pid _ | port _ | ref _ | matchCtx _ | rawStacktrace _ _ | i64 _ | f64 _ | bool _ =>
    refine ⟨(σ.charge X.runtime 1).1, BeamcProofs.CertCheck.TailVals.charge_erase σ 1, ?_⟩
    rw [heq, callFun]
    dsimp only [funUnwrap, run]

end BeamcProofs.RouteB.Checker.ApplyFunRow
