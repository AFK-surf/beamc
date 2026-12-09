import BeamcProofs.Opt.Preserve.Facts
/-
  Passes that only rewrite instruction lists.

  When every block keeps its id, parameters and terminator, and the header is unchanged, the
  structural facts of the verifier carry over as soon as each new instruction's exception
  edge is well formed in the old function.
-/

namespace BeamcProofs.Opt.Preserve

open Aeneas Aeneas.Std Result BeamcCore.Opt
open BeamcProofs.Ssa

/-- `g` differs from `f` only in the instruction lists of its blocks. -/
structure InstrsOnly (f g : ssa.SsaFunction) : Prop where
  header : g = { f with blocks := g.blocks }
  length : g.blocks.val.length = f.blocks.val.length
  id : ∀ b (hf : b < f.blocks.val.length) (hg : b < g.blocks.val.length),
    g.blocks.val[b].id = f.blocks.val[b].id
  params : ∀ b (hf : b < f.blocks.val.length) (hg : b < g.blocks.val.length),
    g.blocks.val[b].params = f.blocks.val[b].params
  term : ∀ b (hf : b < f.blocks.val.length) (hg : b < g.blocks.val.length),
    g.blocks.val[b].term = f.blocks.val[b].term

theorem InstrsOnly.val_types {f g : ssa.SsaFunction} (h : InstrsOnly f g) :
    g.val_types = f.val_types := by
  rw [h.header]

theorem InstrsOnly.edgeOK {f g : ssa.SsaFunction} (h : InstrsOnly f g) {t : ssa.BlockId}
    {args : List ssa.ValId} (e : EdgeOK f t args) : EdgeOK g t args := by
  obtain ⟨ht, hlen, hk⟩ := e
  have htg : t.val < g.blocks.val.length := h.length ▸ ht
  have hp := h.params t.val ht htg
  have hv := h.val_types
  refine ⟨htg, by rw [hp]; exact hlen, fun k hk1 hk2 => ?_⟩
  have hk2' : k < f.blocks.val[t.val].params.val.length := by rw [← hp]; exact hk2
  obtain ⟨ha, hpp, he⟩ := hk k hk1 hk2'
  have ep : g.blocks.val[t.val].params.val[k] = f.blocks.val[t.val].params.val[k] :=
    List.getElem_of_eq (congrArg (·.val) hp) hk2
  refine ⟨by rw [hv]; exact ha, by rw [ep, hv]; exact hpp, ?_⟩
  simp only [ep, hv]
  exact he

theorem InstrsOnly.termOK {f g : ssa.SsaFunction} (h : InstrsOnly f g) {t : ssa.SsaTerm}
    (e : TermOK f t) : TermOK g t := by
  cases t <;> simp only [TermOK] at e ⊢
  case Jump => exact h.edgeOK e
  case Branch =>
    obtain ⟨⟨hc, hb⟩, e1, e2⟩ := e
    exact ⟨⟨by rw [h.val_types]; exact hc, by simp only [h.val_types]; exact hb⟩,
      h.edgeOK e1, h.edgeOK e2⟩
  case Switch =>
    obtain ⟨hc, hd⟩ := e
    exact ⟨fun c hc' => h.edgeOK (hc c hc'), h.edgeOK hd⟩

theorem InstrsOnly.excOK {f g : ssa.SsaFunction} (h : InstrsOnly f g) {ins : ssa.SsaInstr}
    (e : ExcOK f ins) : ExcOK g ins := by
  intro t ht
  obtain ⟨htf, hp⟩ := e t ht
  have htg : t.val < g.blocks.val.length := h.length ▸ htf
  exact ⟨htg, by rw [h.params t.val htf htg]; exact hp⟩

/-- The structural facts carry over when every new instruction occurs in the old block. -/
theorem InstrsOnly.struct {f g : ssa.SsaFunction} (h : InstrsOnly f g) (hs : StructOK f)
    (mem : ∀ b (hf : b < f.blocks.val.length) (hg : b < g.blocks.val.length),
      ∀ ins ∈ g.blocks.val[b].instrs.val, ins ∈ f.blocks.val[b].instrs.val) : StructOK g := by
  obtain ⟨⟨h0, hids, hel, hpl, hety⟩, hblocks⟩ := hs
  have h0g : 0 < g.blocks.val.length := h.length ▸ h0
  have hp0 := h.params 0 h0 h0g
  have hv := h.val_types
  have harity : g.arity = f.arity := by rw [h.header]
  have hptypes : g.param_types = f.param_types := by rw [h.header]
  refine ⟨⟨h0g, fun b hb => ?_, ?_, ?_, fun k hk hk' => ?_⟩, fun b hb => ⟨?_, fun i hi => ?_⟩⟩
  · rw [h.id b (h.length ▸ hb) hb]; exact hids b _
  · rw [hp0, harity]; exact hel
  · rw [hptypes, harity]; exact hpl
  · have hk2 : k < f.blocks.val[0].params.val.length := by rwa [hp0] at hk
    have e : g.blocks.val[0].params.val[k] = f.blocks.val[0].params.val[k] :=
      List.getElem_of_eq (congrArg (·.val) hp0) hk
    obtain ⟨hvv, he⟩ := hety k hk2 (by rwa [hptypes] at hk')
    refine ⟨by rw [e, hv]; exact hvv, ?_⟩
    simp only [e, hv, hptypes]
    exact he
  · rw [h.term b (h.length ▸ hb) hb]
    exact h.termOK (hblocks b (h.length ▸ hb)).1
  · have hbf : b < f.blocks.val.length := h.length ▸ hb
    obtain ⟨j, hj, hjv⟩ := List.getElem_of_mem (mem b hbf hb _ (List.getElem_mem hi))
    rw [← hjv]
    exact h.excOK ((hblocks b hbf).2 j hj)

end BeamcProofs.Opt.Preserve
