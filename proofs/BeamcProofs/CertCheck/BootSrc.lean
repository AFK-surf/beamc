import BeamcProofs.CertCheck.BootCoh

/-!
# Boot: the source side at the entry cut (rule 12, `start_sound`, P3)

The src environment at the entry (`bootEs`): SSA value `v` is the initial register of its slot
(`regs (slot entry v)`, `State.initial`'s `args`). The src walk's start environment binds nothing
(`resize … NONE`), so `EnvDenote` is its readable clause (true by the definition of `bootEs`) and
`ConstRegs` at `(0, 0)` (named premise `hcr`).

The tgt meanings (`vnOf`): a parameter's `Val` node means its declared lane and `bootEs`'s value;
`ValLink` then holds by construction (`boot_valLink`).
-/

open Aeneas Aeneas.Std Result

namespace BeamcProofs.CertCheck.BootSrc

open BeamcCore.CertCheck
open BeamcProofs.SsaSym
open BeamcProofs.Spec FullMachine
open BeamcProofs.Opt.Extracted.CoreToFullSsa (slot)
open BeamcProofs.RouteB.Checker.MachInv (wArena ofExtractedLeaf decodeLeaf)
open BeamcProofs.CertCheck.BootStart (bootValNode)
open BeamcProofs.CertCheck.BootCoh (IsParam)
open BeamcProofs.SsaSym.Ext (absArena absNode)

/-- The src environment at the entry. -/
noncomputable def bootEs (regs : RegFile) (entry : List BeamcCore.Opt.ssa.ValId)
    (lit : Nat → Option FullVal) (names : List String) (mark : Nat) : Env :=
  open Classical in
  { val := fun n => if h : ∃ v : BeamcCore.Opt.ssa.ValId, v.val = n
      then regs (slot entry (Classical.choose h)) else none
    literal := lit
    names := names
    rawMark := mark }

theorem bootEs_val {regs entry lit names mark} (v : BeamcCore.Opt.ssa.ValId) :
    (bootEs regs entry lit names mark).val v.val = regs (slot entry v) := by
  have h : ∃ w : BeamcCore.Opt.ssa.ValId, w.val = v.val := ⟨v, rfl⟩
  have e : Classical.choose h = v := UScalar.eq_of_val_eq (Classical.choose_spec h)
  simp only [bootEs, dif_pos h, e]

/-- **The src side of the entry contract.** -/
theorem boot_src {f : BeamcCore.Opt.ssa.SsaFunction} {entry : List BeamcCore.Opt.ssa.ValId}
    {regs : RegFile} {lit : Nat → Option FullVal} {names : List String} {mark : Nat} {ar : Arena}
    {ps : certcheck_mach.path_check.P}
    (hnone : ∀ i ∈ ps.env.val, i = ssa_sym.sym.NONE)
    (hcr : BeamcProofs.SsaSym.Ext.ConstRegs f (bootEs regs entry lit names mark) entry regs (0, 0))
    (hty : ∀ (v : BeamcCore.Opt.ssa.ValId) t x, f.val_types.val[v.val]? = some t →
      regs (slot entry v) = some x → LaneValue t x)
    (hlitT : ∀ n x, lit n = some x → FullVal.TermShape x)
    (hnr : ∀ v : BeamcCore.Opt.ssa.ValId, ps.readable.val[v.val]? = some true → ¬ BeamcProofs.SsaSym.Ext.RawId f v) :
    BeamcProofs.SsaSym.Ext.EnvDenote ar (bootEs regs entry lit names mark) f entry ps regs (0, 0) ∧
      EnvTyped f (bootEs regs entry lit names mark) ∧ (bootEs regs entry lit names mark).literal = lit ∧
      (bootEs regs entry lit names mark).names = names := by
  have none : ∀ (v : BeamcCore.Opt.ssa.ValId) (i : Nat),
      (BeamcProofs.SsaSym.Ext.envOf ps)[v.val]? = some i → i = BeamcProofs.SsaSym.NONE := by
    intro v i hv
    unfold BeamcProofs.SsaSym.Ext.envOf at hv
    rw [List.getElem?_map] at hv
    obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp hv
    rw [hnone x (List.mem_of_getElem? hx)]
    exact BeamcProofs.SsaSym.Ext.none_val
  refine ⟨⟨fun v i hv ne => absurd (none v i hv) ne, fun v _ hr => .of_eq (hnr v hr) (bootEs_val v), hcr,
    fun v i hv ne => absurd (none v i hv) ne, fun v i hv ne => absurd (none v i hv) ne⟩, ⟨?_, hlitT⟩, rfl, rfl⟩
  intro n t x ht hx
  simp only [bootEs] at hx
  split at hx
  · rename_i h
    have hv := Classical.choose_spec h
    exact hty _ t x (by rw [hv]; exact ht) hx
  · cases hx

/-- The tgt meaning of a value at the entry: a parameter's declared lane and src value. -/
noncomputable def vnOf (f : BeamcCore.Opt.ssa.SsaFunction) (Es : Env) (P : Nat → Prop) (u : Nat) :
    Option (BeamcCore.Opt.ssa.ValType × FullVal) :=
  open Classical in
  if P u then
    match f.val_types.val[u]?, Es.val u with
    | some t, some x => some (t, x)
    | _, _ => none
  else none

theorem ofExtractedLeaf_val_inv {n : BeamcCore.Opt.ssa_sym.sym.Node} {u : U32}
    (h : ofExtractedLeaf n = .Val u) : n = .Val u := by
  cases n <;> simp [ofExtractedLeaf, decodeLeaf, BeamcProofs.SsaSym.W.ofExtracted] at h
  case Val k => rw [h]
  case Opaque k a b => split_ifs at h <;> simp_all

/-- **`ValLink`** at the entry: by construction of `vnOf`. -/
theorem boot_valLink {f : BeamcCore.Opt.ssa.SsaFunction} {Es : Env} {P : Nat → Prop}
    {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {Ew : BeamcProofs.SsaSym.W.WEnv}
    (hvn : Ew.valNode = bootValNode (wArena ar) (vnOf f Es P)) :
    BeamcProofs.CertCheck.CutWalk.ValLink ar ar Ew Es := by
  intro i t v hi hn
  rw [hvn] at hn
  unfold bootValNode at hn
  split at hn
  · rename_i u hu
    unfold vnOf at hn
    split at hn
    · split at hn
      · rename_i t' x _ hx
        cases hn
        have hw : ar.nodes.val[i]? = some (.Val u) := by
          simp only [wArena, List.getElem?_map] at hu
          obtain ⟨n, hn', e⟩ := Option.map_eq_some_iff.mp hu
          rw [hn', ofExtractedLeaf_val_inv e]
        unfold denote
        simp only [absArena, List.getElem?_map, hw, Option.map_some, absNode]
        exact hx
      · cases hn
    · cases hn
  · cases hn

/-- The parameters' meanings for `boot_cohAtE_entry`'s `hP`. -/
theorem vnOf_hP {f : BeamcCore.Opt.ssa.SsaFunction} {Es : Env} {P : Nat → Prop}
    {view : BeamcProofs.Sim.HeapView} {w : Nat → BitVec 64}
    (h : ∀ u, P u → ∃ t x, f.val_types.val[u]? = some t ∧ Es.val u = some x ∧
      BeamcProofs.Sim.LaneRepr view t (w u) x) :
    ∀ u, P u → ∃ t x, vnOf f Es P u = some (t, x) ∧ BeamcProofs.Sim.LaneRepr view t (w u) x := by
  intro u hp
  obtain ⟨t, x, ht, hx, hr⟩ := h u hp
  exact ⟨t, x, by simp [vnOf, hp, ht, hx], hr⟩

end BeamcProofs.CertCheck.BootSrc
