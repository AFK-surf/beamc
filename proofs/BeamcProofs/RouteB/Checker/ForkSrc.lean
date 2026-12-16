import BeamcProofs.SsaSym.SrcWalk

/-!
# The src fork (`RULES.md` §6), the parts that do not need its extraction

`Decision::Fork { merge }` at a src `Branch`: the checker walks both arms (pure rows only, inner
branches decided by derivation, no nested fork), requires the open arms to enter `merge` with the
same block-parameter nodes, restores the src environment to the one before the fork, binds
`merge`'s parameters and cuts source 3 back. `fork_sound` (P2) says: whichever arm the source
takes, the source reaches row 0 of `merge` and the checker's state there denotes it.

What is here, ahead of the Rust (R3, 12-16 04:00):
* `envDenote_restore`: the restored environment denotes the registers at `merge` when every value
  it binds is bound to the same node in the walked arm, and every value it leaves to the start
  contract (`NONE`, readable) the arm left alone too.
* `ArmKeeps` / `envDenote_merge`: the checker's "no arm row or intermediate `bind_params` rebinds a
  value bound before the fork" check (readable start-contract values counted as bound) gives those
  premises once `merge`'s parameters are bound on both environments to the same nodes.
The arms are walked by their own functions (`fork_arm` / `arm_row` / `arm_term` / `arm_decide` /
`arm_bind`, R3); their walk soundness follows the pattern of `src_rows_sound` / `src_edge_sound` and
is stated, with `fork_sound`, on the extracted fork.
-/

namespace BeamcProofs.SsaSym.Ext
open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open BeamcProofs.SsaSym
open Spec FullMachine FullSsa
open BeamcProofs.Opt.Extracted.CoreToFullSsa
open BeamcProofs.Opt.FullPassSound (eraseRuntimeEvents)

variable {World : Type}

/-- **Restoring the environment** (§6.4): `EnvDenote` passes from the arm's environment `pA` to
the restored one `pM` when `pM` binds each value to the node `pA` binds it to, and each value `pM`
leaves to the start contract (`NONE`, readable) is so in `pA` as well. The register file and the
position are the arm's (the constants of `ConstRegs` do not depend on the environment). -/
theorem envDenote_restore {ar : Arena} {E : Env} {f : ssa.SsaFunction} {entry : List ssa.ValId}
    {pA pM : BeamcCore.CertCheck.certcheck_mach.path_check.P} {regs : RegFile} {pos : Nat × Nat}
    (h : EnvDenote ar E f entry pA regs pos)
    (bound : ∀ (v : ssa.ValId) (i : Nat), (envOf pM)[v.val]? = some i → i ≠ NONE →
      (envOf pA)[v.val]? = some i)
    (contract : ∀ (v : ssa.ValId), (envOf pM)[v.val]? = some NONE →
      pM.readable.val[v.val]? = some true →
      (envOf pA)[v.val]? = some NONE ∧ pA.readable.val[v.val]? = some true) :
    EnvDenote ar E f entry pM regs pos :=
  ⟨fun v i hv ne => h.1 v i (bound v i hv ne) ne,
   fun v hv hr => (contract v hv hr).elim fun a b => h.2.1 v a b,
   h.2.2.1,
   fun v i hv ne => h.2.2.2 v i (bound v i hv ne) ne⟩

/-- An arm's walk never rebinds a value the environment `p0` before the fork binds or leaves to
the start contract (§6.2, with readable values counted as bound): such a value keeps its entry; and
the walk does not change which values are readable. -/
def ArmKeeps (p0 pA : BeamcCore.CertCheck.certcheck_mach.path_check.P) : Prop :=
  pA.readable = p0.readable ∧
  ∀ (v : ssa.ValId) (x : Nat), (envOf p0)[v.val]? = some x →
    (x ≠ NONE ∨ p0.readable.val[v.val]? = some true) → (envOf pA)[v.val]? = some x

/-- **The state at `merge`** (§6.3–6.4): `merge`'s parameters bound on the restored environment
`p0` (`bind_params f p0 merge a = pM`) and on the arm's (`bind_params f pA merge a = pA'`, the same
nodes `a`). If the arm kept `p0`'s values, `EnvDenote` passes from `pA'` to `pM`. -/
theorem envDenote_merge {ar : Arena} {E : Env} {f : ssa.SsaFunction} {entry : List ssa.ValId}
    {regs : RegFile} {pos : Nat × Nat}
    {p0 pA pA' pM : BeamcCore.CertCheck.certcheck_mach.path_check.P} {t : U32} {a : Slice U32}
    (keep : ArmKeeps p0 pA)
    (nodup : ∀ tb, f.blocks.val[t.val]? = some tb → tb.params.val.Nodup)
    (hA : BeamcCore.CertCheck.certcheck_mach.path_check.bind_params f pA t a = ok (true, pA'))
    (hM : BeamcCore.CertCheck.certcheck_mach.path_check.bind_params f p0 t a = ok (true, pM))
    (h : EnvDenote ar E f entry pA' regs pos) :
    EnvDenote ar E f entry pM regs pos := by
  obtain ⟨tb, htb, hlen, rA, -, -, -, oA, pA2⟩ := bind_params_spec hA
  obtain ⟨tb', htb', -, rM, -, -, -, oM, pM2⟩ := bind_params_spec hM
  rw [htb] at htb'
  cases htb'
  have nd := nodup tb htb
  have param : ∀ (v : ssa.ValId), v ∈ tb.params.val →
      (envOf pM)[v.val]? = (envOf pA')[v.val]? := by
    intro v hv
    obtain ⟨q, h1, rfl⟩ := List.getElem_of_mem hv
    have h2 : q < a.val.length := by omega
    rw [pM2 nd q h1 h2, pA2 nd q h1 h2]
  have read : pM.readable = pA'.readable := by rw [rM, rA, keep.1]
  have same : ∀ (v : ssa.ValId) (x : Nat), (envOf pM)[v.val]? = some x →
      (x ≠ NONE ∨ pM.readable.val[v.val]? = some true) → (envOf pA')[v.val]? = some x := by
    intro v x hv hx
    by_cases hp : v ∈ tb.params.val
    · rw [← param v hp]; exact hv
    · rw [oA v hp]; rw [oM v hp] at hv; rw [rM] at hx; exact keep.2 v x hv hx
  refine envDenote_restore h (fun v i hv ne => same v i hv (.inl ne)) (fun v hv hr => ?_)
  exact ⟨same v NONE hv (.inr hr), by rw [← read]; exact hr⟩

end BeamcProofs.SsaSym.Ext
