/- Agreement on retained SSA values, allowing dead and no-longer-defined ids to differ. -/
import BeamcProofs.Opt.PassSound.Rewrite

namespace BeamcProofs.Opt.PassSound

open BeamcProofs.Spec
open BeamcProofs.Sim.SsaToMach (Bank Action Control operands eval takeEdge branchEdge switchEdge
  readMany readMany_ssa writeMany writeMany_ssa writeOne)

abbrev Keep := Ssa.FuncId → Ssa.ValId → Prop

def EnvRefines (keep : Nat → Prop) (src dst : Ssa.Env) : Prop :=
  ∀ x v, keep x → src x = some v → dst x = some v

theorem EnvRefines.refl (keep : Nat → Prop) (src : Ssa.Env) : EnvRefines keep src src :=
  fun _ _ _ h => h

theorem EnvRefines.readMany {keep : Nat → Prop} {src dst : Ssa.Env} {as vs}
    (h : EnvRefines keep src dst) (hk : ∀ x ∈ as, keep x) (hr : readMany src as = some vs) :
    readMany dst as = some vs := by
  induction as generalizing vs with
  | nil => exact hr
  | cons a as ih =>
    cases ha : src a with
    | none => simp [Sim.SsaToMach.readMany, ha] at hr
    | some v =>
      cases hs : Sim.SsaToMach.readMany src as with
      | none => simp [Sim.SsaToMach.readMany, ha, hs] at hr
      | some ws =>
        have hp := h a v (hk a (by simp)) ha
        have ht := ih (fun x hx => hk x (List.mem_cons_of_mem _ hx)) hs
        simpa [Sim.SsaToMach.readMany, hp, ht] using (show some (v :: ws) = some vs by simpa [Sim.SsaToMach.readMany, ha, hs] using hr)

theorem EnvRefines.getVs {keep : Nat → Prop} {src dst : Ssa.Env} {as vs}
    (h : EnvRefines keep src dst) (hk : ∀ x ∈ as, keep x) (hr : Ssa.getVs src as = some vs) :
    Ssa.getVs dst as = some vs := by
  simpa only [readMany_ssa] using h.readMany hk (by simpa only [readMany_ssa] using hr)

theorem EnvRefines.setVs {keep : Nat → Prop} {src dst src' : Ssa.Env} {ds vs}
    (h : EnvRefines keep src dst) (hs : Ssa.setVs src ds vs = some src') :
    ∃ dst', Ssa.setVs dst ds vs = some dst' ∧ EnvRefines keep src' dst' := by
  induction ds generalizing src dst vs with
  | nil =>
    cases vs with
    | nil => cases hs; exact ⟨dst, rfl, h⟩
    | cons => cases hs
  | cons d ds ih =>
    cases vs with
    | nil => cases hs
    | cons v vs =>
      exact ih (src := Ssa.setV src d v) (dst := Ssa.setV dst d v)
        (fun x w hk hw => by
          by_cases he : x = d
          · simpa [Ssa.setV, he] using hw
          · simpa [Ssa.setV, he] using h x w hk (by simpa [Ssa.setV, he] using hw))
        hs

theorem EnvRefines.ignoreWrites {keep : Nat → Prop} {src dst src' : Ssa.Env} {ds vs}
    (h : EnvRefines keep src dst) (hs : Ssa.setVs src ds vs = some src')
    (hn : ∀ d ∈ ds, ¬ keep d) : EnvRefines keep src' dst := by
  intro x v hx hv
  have hnot : x ∉ ds := fun hm => hn x hm hx
  have hw : writeMany src ds vs = some src' := by simpa only [writeMany_ssa] using hs
  have he := Sim.SsaToMach.writeMany_keep hw hnot
  exact h x v hx (he.symm.trans hv)

private theorem takeEdge_refines {keep : Nat → Prop} {src dst : Ssa.Env} {b as}
    (h : EnvRefines keep src dst) (hk : ∀ x ∈ as, keep x) (hv : takeEdge src b as ≠ .stuck) :
    takeEdge dst b as = takeEdge src b as := by
  cases he : readMany src as with
  | none => simp [takeEdge, he] at hv
  | some vs => simp [takeEdge, he, h.readMany hk he]

/-- A defined source effect reads only present operands, so retained-value agreement suffices. -/
theorem eval_refines {keep : Nat → Prop} {src dst : Ssa.Env} {c : Control Nat}
    (h : EnvRefines keep src dst) (hk : ∀ x ∈ operands c, keep x)
    (hv : eval src c ≠ .ok .stuck) : eval dst c = eval src c := by
  cases c with
  | jump b as =>
    exact congrArg Except.ok (takeEdge_refines h hk (fun he => hv (congrArg Except.ok he)))
  | run p =>
    cases p with
    | charge k => rfl
    | run as op =>
      cases he : readMany src as with
      | none => simp [eval, he] at hv
      | some vs =>
        have hread := h.readMany (as := as) hk he
        simp [eval, he, hread]
  | branch c t e =>
    cases hc : src c with
    | none => simp [eval, branchEdge, hc] at hv
    | some v =>
      have hd := h c v (hk c (by simp [operands])) hc
      cases he : branchEdge (some v) t e with
      | none => simp [eval, hc, he] at hv
      | some edge =>
        obtain ⟨b, as⟩ := edge
        have hcase : (b, as) = t ∨ (b, as) = e := by
          cases v <;> simp [branchEdge] at he
          split at he <;> simp_all
        have hargs : ∀ x ∈ as, keep x := by
          intro x hx
          apply hk
          rcases hcase with he' | he' <;> simp [operands, ← he', hx]
        have hs : takeEdge src b as ≠ .stuck := by simpa [eval, hc, he] using hv
        simp [eval, hc, hd, he, takeEdge_refines h hargs hs]
  | switch c cases e =>
    cases hc : src c with
    | none => simp [eval, switchEdge, hc] at hv
    | some v =>
      have hd := h c v (hk c (by simp [operands])) hc
      cases he : cases.find? (fun k => valEqExact k.1.toVal v) with
      | none =>
        have hs : takeEdge src e.1 e.2 ≠ .stuck := by simpa [eval, switchEdge, hc, he] using hv
        simp [eval, switchEdge, hc, hd, he,
          takeEdge_refines h (fun x hx => hk x (by simp [operands, hx])) hs]
      | some k =>
        have hm := List.mem_of_find?_eq_some he
        have hs : takeEdge src k.2.1 k.2.2 ≠ .stuck := by simpa [eval, switchEdge, hc, he] using hv
        have hargs : ∀ x ∈ k.2.2, keep x := by
          intro x hx
          exact hk x (by
            simp only [operands, List.mem_append, List.mem_cons, List.mem_flatMap]
            exact Or.inl (Or.inr ⟨k, hm, hx⟩))
        simp [eval, switchEdge, hc, hd, he, takeEdge_refines h hargs hs]

end BeamcProofs.Opt.PassSound
