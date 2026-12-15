import BeamcProofs.CertCheck.CutInv
import BeamcProofs.CertCheck.CohGrow

/-! # From the contract to the walk start (LV, CUT-SWITCH `StartOb`)

Between the contract's preamble (`StartRun`, ending at `start_facts`) and the walk's first
iteration, `path` only interns nodes (`paired_results`): the state is unchanged and the arena
grows. `cohAtE_grow` carries the named coherent valuation across that growth, keeping the value
nodes' meanings (`ValLink`) and the entry CSRs (`entryCsr`). -/

open Aeneas Aeneas.Std Result

namespace BeamcProofs.CertCheck.CutWalk

open BeamcCore.CertCheck
open BeamcProofs.SsaSym.W
open BeamcProofs.CertCheck.Coh
open BeamcProofs.CertCheck.Walk
open BeamcProofs.RouteB.Checker.MachInv

/-- **`CohAtE` across arena growth with the state fixed**, the value nodes' meanings and the CSR
words kept. -/
theorem cohAtE_grow (R : Reads) {lits : certcheck_word.Lits} {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena}
    {st : certcheck_mach.MState} {E : WEnv} {ρ : Nat → BitVec 64} {φ : Nat → FlagState}
    (c : CohAtE R lits (ar, st) E ρ φ) (g : Grow (ar, st) (ar', st)) (fa : Facts ar') :
    ∃ E' ρ' φ', CohAtE R lits (ar', st) E' ρ' φ' ∧
      (∀ i, i < ar.nodes.val.length → E'.valNode i = E.valNode i) ∧
      (∀ k v, E.csr k = some v → E'.csr k = some v) := by
  obtain ⟨b, bm, rb, lb, hc, opq, cov, lt, lrl⟩ := c
  obtain ⟨E', ρ', φ', hc', opq', -, hρ, hlive, hval, hcsr⟩ :=
    BeamcProofs.CertCheck.CohGrow.cohGrow_env R hc opq ⟨b, bm, rb⟩ g fa
  have hlen : ar.nodes.val.length ≤ ar'.nodes.val.length := g.1.length_le
  have gs : BeamcProofs.CertCheck.AddSound.Grows ar ar' := ⟨g.1, g.2⟩
  refine ⟨E', ρ', φ', ⟨⟨b.1, fun r x h => lt_of_lt_of_le (b.2.1 r x h) hlen, ?_⟩,
    fun e he => ⟨lt_of_lt_of_le (bm e he).1 hlen, lt_of_lt_of_le (bm e he).2 hlen⟩,
    ⟨fun h => lt_of_lt_of_le (rb.1 h) hlen, fun t ht => lt_of_lt_of_le (rb.2 t ht) hlen⟩,
    fun p hp => lt_of_lt_of_le (lb p hp) hlen, hc', opq',
    fun x hx => ((cov x hx).mono gs).monoL hlive,
    LitsTrue.extend lt lb hρ,
    fun p hp => ((lrl p hp).mono gs).monoL hlive⟩, hval, hcsr⟩
  rcases b.2.2 with h | h
  · exact .inl h
  · exact .inr (lt_of_lt_of_le h hlen)

end BeamcProofs.CertCheck.CutWalk
