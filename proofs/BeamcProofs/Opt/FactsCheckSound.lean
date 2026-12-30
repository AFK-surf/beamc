/-
`beamc_core::opt::facts::check_function`: local soundness of the facts checker, proved on the
Aeneas extraction in `BeamcCore/Opt/Funs.lean`.

If `check_function` marks nothing (answers `false`) for function `fi`, then in every
executable block of `fi`:

* (`fi` accepted) every instruction's definitions get, from `transfer`, facts below their
  claims; every feasible normal edge passes, after refinement by the branch condition,
  facts below the target block's parameter claims (`EdgesOK`); returned values are below
  the return claims, a direct tail call's callee returns within them, and other tail calls
  only appear when every return claim is `Any` (`TermOK`);
* (any `fi`) every direct call or direct tail call of an accepted function passes
  arguments within that function's parameter claims (`ParamsOK`).

The checker's primitives are stated by their closed forms (`leqP`, `getP`, `EdgeOK`,
`ParamsOK`), connecting to `FactsSound.lean` (`leq_sound`: `leqP a b` means γ(a) ⊆ γ(b)).
Modules: `FactsCheck/{Base,Instr,Term,Edges,Block}.lean`.
-/
import BeamcProofs.Opt.FactsCheck.Block

open Aeneas Aeneas.Std Result ControlFlow

set_option linter.unusedSimpArgs false

namespace BeamcCore.Opt.FactsCheckProofs
open BeamcCore.Opt
open BeamcCore.Opt.InterfProofs (bind_eq_ok bmem contains_eq vidx_ok sidx_ok add1_ok cast_usize loop_ind)

/-- Direct calls and tail calls of accepted functions from block `blk` of function `fi`
respect the callee's parameter claims. -/
def CallsOK (p : ssa.SsaProgram) (fi : Nat) (blk : ssa.SsaBlock) (facts : opt.facts.Facts) : Prop :=
  (∀ i (hi : i < blk.instrs.val.length) dsts callee args x, blk.instrs.val[i] = .CallDirect dsts callee args x →
    callee.val < p.functions.val.length → bmem facts.accepted callee.val = true →
    ParamsOK p callee.val args.val (valsOf facts fi) facts) ∧
  (∀ callee args, blk.term = .TailCallDirect callee args →
    callee.val < p.functions.val.length → bmem facts.accepted callee.val = true →
    ParamsOK p callee.val args.val (valsOf facts fi) facts)

theorem calls_of_block (p : ssa.SsaProgram) (fi : Nat) (blk : ssa.SsaBlock) (defs : Slice opt.cfg.DefSite)
    (facts : opt.facts.Facts) (h : BlockOK p fi blk defs facts) : CallsOK p fi blk facts := by
  obtain ⟨hi, -, ht⟩ := h
  refine ⟨fun i hil dsts callee args x e hc hacc => ?_, fun callee args e hc hacc => ?_⟩
  · obtain ⟨f, vals, out, ds, -, hv, -, -, -, hcall⟩ := hi i hil
    have := hcall dsts callee args x e hc hacc
    have hvv : vals.val = valsOf facts fi := by simp [valsOf, hv]
    rw [hvv] at this; exact this
  · unfold TermOK at ht
    rw [e] at ht
    exact (ht hc).1 hacc

/-- The executable blocks of function `fi` under `facts`. -/
def Exec (facts : opt.facts.Facts) (fi b : Nat) : Prop :=
  ∃ e, facts.exec.val[fi]? = some e ∧ bmem e b = true

theorem check_function_cases (p : ssa.SsaProgram) (fi : Std.Usize) (defs : Slice opt.cfg.DefSite)
    (facts : opt.facts.Facts) (bad bad' : opt.facts.Marks)
    (h : opt.facts.check_function p fi defs facts bad = ok (false, bad')) :
    ∃ f, p.functions.val[fi.val]? = some f ∧
      ((∀ b (hb : b < f.blocks.val.length), Exec facts fi.val b → BlockOK p fi.val f.blocks.val[b] defs facts) ∨
       (bmem facts.accepted fi.val = false ∧
        ∀ b (hb : b < f.blocks.val.length), NoAcceptedCall p facts f.blocks.val[b])) := by
  unfold opt.facts.check_function at h
  rw [contains_eq, bind_ok] at h
  rw [bind_eq_ok] at h; obtain ⟨rel, hrel, h⟩ := h
  split at h
  · rename_i hr
    rw [bind_eq_ok] at h; obtain ⟨sf, hsf, h⟩ := h
    obtain ⟨hfl, rfl⟩ := vidx_ok _ _ _ hsf
    refine ⟨_, List.getElem?_eq_getElem hfl, Or.inl ?_⟩
    unfold opt.facts.check_function_loop at h
    have key := mloop _ (fun (s : opt.facts.Marks × Bool × Std.Usize) => s.2.2.val) (fun s => s.2.1)
      (fun (y : Bool × opt.facts.Marks) => y.1) (p.functions.val[fi.val]).blocks.val.length
      (fun j => ∀ (hj : j < (p.functions.val[fi.val]).blocks.val.length), Exec facts fi.val j →
        BlockOK p fi.val (p.functions.val[fi.val]).blocks.val[j] defs facts)
      ?_ ?_ _ _ h rfl
    · intro b hb hx; exact key.2 b (by simp) hb hb hx
    · rintro ⟨b0, m0, k0⟩ y hy
      simp only [opt.facts.check_function_loop.body] at hy
      split at hy
      · simp [bind_tc_eq, bind_eq_ok] at hy
      · rename_i hge; simp at hy; subst hy; simp at hge ⊢; omega
    · rintro ⟨b0, m0, k0⟩ s' hs
      simp only [opt.facts.check_function_loop.body] at hs
      split at hs
      · rename_i hlt
        rw [bind_eq_ok] at hs; obtain ⟨⟨b1, bad1⟩, hb1, hs⟩ := hs
        simp only [uncurry_apply_pair] at hs
        rw [bind_eq_ok] at hs; obtain ⟨m1, hm1, hs⟩ := hs
        rw [bind_eq_ok] at hs; obtain ⟨k1, hk1, hs⟩ := hs
        simp at hs; subst hs
        have hk1v := add1_ok _ _ hk1
        refine ⟨by simp [hk1v], by simpa using hlt, fun hm => ?_⟩
        simp only at hm ⊢
        split at hm1
        · simp at hm1; subst hm1; simp at hm
        · rename_i hb; simp at hm1 hb; subst hm1; subst hb
          refine ⟨hm, fun hj ⟨e, he, hbe⟩ => ?_⟩
          exact block_at_false p fi k0 defs facts _ _ hb1 e he hbe _
            (List.getElem?_eq_getElem (by simpa using hfl)) _ (List.getElem?_eq_getElem hj)
      · simp at hs
  · rename_i hr
    simp at hr
    split at hrel
    · simp at hrel; simp [hrel] at hr
    · rename_i hacc
      rw [hr] at hrel
      obtain ⟨f, hf, hno⟩ := any_callee_false _ _ _ hrel
      exact ⟨f, hf, Or.inr ⟨by simpa using hacc, hno⟩⟩

/-- **Local soundness of the facts checker.** If `check_function` marks nothing for an
accepted function, every executable block of it satisfies its claims (`BlockOK`). -/
theorem check_function_sound (p : ssa.SsaProgram) (fi : Std.Usize) (defs : Slice opt.cfg.DefSite)
    (facts : opt.facts.Facts) (bad bad' : opt.facts.Marks)
    (h : opt.facts.check_function p fi defs facts bad = ok (false, bad'))
    (hacc : bmem facts.accepted fi.val = true) :
    ∃ f, p.functions.val[fi.val]? = some f ∧
      ∀ b (hb : b < f.blocks.val.length), Exec facts fi.val b →
        BlockOK p fi.val f.blocks.val[b] defs facts := by
  obtain ⟨f, hf, hc⟩ := check_function_cases _ _ _ _ _ _ h
  refine ⟨f, hf, ?_⟩
  rcases hc with hc | ⟨hna, -⟩
  · exact hc
  · simp [hacc] at hna

/-- Whatever function `fi` is, if `check_function` marks nothing, its executable blocks call
accepted functions only with arguments within their parameter claims. -/
theorem check_function_calls (p : ssa.SsaProgram) (fi : Std.Usize) (defs : Slice opt.cfg.DefSite)
    (facts : opt.facts.Facts) (bad bad' : opt.facts.Marks)
    (h : opt.facts.check_function p fi defs facts bad = ok (false, bad')) :
    ∃ f, p.functions.val[fi.val]? = some f ∧
      ∀ b (hb : b < f.blocks.val.length), Exec facts fi.val b → CallsOK p fi.val f.blocks.val[b] facts := by
  obtain ⟨f, hf, hc⟩ := check_function_cases _ _ _ _ _ _ h
  refine ⟨f, hf, fun b hb hx => ?_⟩
  rcases hc with hc | ⟨-, hno⟩
  · exact calls_of_block _ _ _ _ _ (hc b hb hx)
  · obtain ⟨h1, h2⟩ := hno b hb
    refine ⟨fun i hi dsts callee args x e hcl hacc => ?_, fun callee args e hcl hacc => ?_⟩
    · simp [h1 i hi dsts callee args x e hcl] at hacc
    · simp [h2 callee args e hcl] at hacc

end BeamcCore.Opt.FactsCheckProofs
