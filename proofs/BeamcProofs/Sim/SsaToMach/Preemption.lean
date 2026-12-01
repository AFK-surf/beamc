/- Use the extracted verifier's CFG ranking on the lowered intraprocedural machine. -/
import BeamcProofs.Sim.SsaToMach.Reductions
import BeamcProofs.Ssa.VerifyCert

namespace BeamcProofs.Sim.SsaToMach

open Aeneas Aeneas.Std
open BeamcProofs.Spec
open BeamcProofs.Spec.Mach (RedsMachine RedsContract QuietRun ReductionCertificate mach_bounded_preemption)
open BeamcProofs.Ssa (pp ppEdge ppReds)

def Advances : Except Nat (Action Nat) → Prop
  | .error _ | .ok (.write _ _) => True
  | _ => False

/-- A correspondence between the reference program's local control groups and the CFG of
the extracted function. It is stated on code and possible local effects of code groups.
Interprocedural transfers use a separate graph and are outside this function's certificate. -/
structure CfgProjection (p : Spec.Ssa.Program) (f : Nat) (raw : BeamcCore.Opt.ssa.SsaFunction) : Prop where
  fallthrough : ∀ b i c, codeAt p ⟨f, b, i⟩ = some c → ∀ env, Advances (eval env c) →
    ppEdge raw (pp b i) (pp b (i + 1))
  transfer : ∀ b i c, codeAt p ⟨f, b, i⟩ = some c → ∀ env t vs, eval env c = .ok (.jump t vs) →
    ppEdge raw (pp b i) (pp t 0)
  positive : ∀ b i, ppReds raw (pp b i) →
    ∃ c cost, codeAt p ⟨f, b, i⟩ = some c ∧ c.cost? = some cost ∧ 0 < cost

/-- Restrict the machine to instructions and intra-function edges of function `f`. -/
def localRedsMachine (p : Program) (f : Nat) : RedsMachine :=
  redsView p (fun pt => pp pt.block pt.ip) (fun u => ⟨f, u.unpair.1, u.unpair.2⟩)
    (fun s tag _ => s.point.func = f ∧ tag = true)

theorem local_redsContract (p : Program) (f : Nat) : RedsContract (localRedsMachine p f) := by
  apply redsView_contract
  rintro ⟨⟨sf, sb, si⟩, _, _, _⟩ tag s' ⟨h, _⟩
  simp [pp, Nat.unpair_pair, ← h]

private theorem local_projects {p : Spec.Ssa.Program} {l : Placement} {f : Nat}
    {raw : BeamcCore.Opt.ssa.SsaFunction} (h : CfgProjection p f raw)
    {s s' : State} {ev} (hf : s.point.func = f) (hs : stepMach (lower p l) s = .next true ev s') :
    ppEdge raw (pp s.point.block s.point.ip) (pp s'.point.block s'.point.ip) := by
  cases hc : codeAt p s.point with
  | none => simp [stepMach, lower, hc] at hs
  | some c =>
    let env : Spec.Ssa.Env := fun x => s.bank (l s.point.func x)
    have hstep : execute (lower p l) s (eval s.bank (c.map (l s.point.func))) = .next true ev s' := by
      simpa [stepMach, lower, hc] using hs
    rw [eval_map (s := env) (m := s.bank) (l s.point.func) c (fun _ _ => rfl)] at hstep
    have hp : s.point = ⟨f, s.point.block, s.point.ip⟩ := by
      cases hpt : s.point with
      | mk sf sb si =>
        have he : sf = f := by simpa [hpt] using hf
        simp [he]
    have hcode : codeAt p ⟨f, s.point.block, s.point.ip⟩ = some c := hp ▸ hc
    obtain hseq | ⟨target, vs, hvalue, ht⟩ := execute_local hstep
    · rcases hseq with ⟨ht, k, hk⟩ | ⟨ht, ds, vs, hw⟩
      · rw [ht]
        apply h.fallthrough _ _ c hcode env
        cases he : eval env c <;> simp [he, Except.map, Advances] at hk ⊢
      · rw [ht]
        apply h.fallthrough _ _ c hcode env
        cases he : eval env c with
        | error k => simp [he, Except.map] at hw
        | ok a =>
          cases a <;> simp [he, Except.map, Action.map, Advances] at hw ⊢
    · rw [ht]
      apply h.transfer _ _ c hcode env target vs
      cases he : eval env c with
      | error k => simp [he, Except.map] at hvalue
      | ok a =>
        cases a <;> simp [he, Except.map, Action.map] at hvalue ⊢
        exact hvalue

theorem lower_reduction_certificate {p : Spec.Ssa.Program} {l : Placement} {f : Nat}
    {raw : BeamcCore.Opt.ssa.SsaFunction} (h : CfgProjection p f raw)
    (hv : BeamcCore.Opt.ssa.verify.verify_code raw = Aeneas.Std.Result.ok 0#u8) :
    ∃ R, Nonempty (ReductionCertificate (localRedsMachine (lower p l) f) R) := by
  apply BeamcProofs.Ssa.verify_reduction_certificate raw hv
  · rintro u v ⟨s, e, s', ⟨tag, ev, hs, _, hf, ht⟩, rfl, rfl⟩
    subst tag
    exact local_projects h hf hs
  · intro u hu
    have hpc : pp u.unpair.1 u.unpair.2 = u := Nat.pair_unpair u
    have hr : ppReds raw (pp u.unpair.1 u.unpair.2) := by rw [hpc]; exact hu
    obtain ⟨c, k, hc, hk, hk0⟩ := h.positive u.unpair.1 u.unpair.2 hr
    change 0 < (chargeAt (lower p l) ⟨f, u.unpair.1, u.unpair.2⟩).getD 0
    simpa [chargeAt, lower, hc, hk] using hk0

/-- Verified CoreSSA gives a bound on yield-free machine groups within the function. -/
theorem lower_bounded_preemption {p : Spec.Ssa.Program} {l : Placement} {f : Nat}
    {raw : BeamcCore.Opt.ssa.SsaFunction} (h : CfgProjection p f raw)
    (hv : BeamcCore.Opt.ssa.verify.verify_code raw = Aeneas.Std.Result.ok 0#u8) :
    ∃ R, ∀ n s s', QuietRun (localRedsMachine (lower p l) f) n s s' →
      n ≤ s.redsLeft * (R + 1) + R := by
  obtain ⟨R, ⟨cert⟩⟩ := lower_reduction_certificate (l := l) h hv
  exact ⟨R, mach_bounded_preemption _ R cert (local_redsContract _ _)⟩

end BeamcProofs.Sim.SsaToMach
