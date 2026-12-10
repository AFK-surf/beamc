import BeamcProofs.Opt.Preserve.MergeRows
import BeamcProofs.Opt.Preserve.PruneUses
import BeamcProofs.Opt.Extracted.TcoPrepend
/-
  The block layout of a transforming `opt.tco.tco` run and the structural facts of its output.

  Input block `b` sits at `tcoIdx n b` of the output (`n` = input block count): the old entry
  moves to `n`, every other block stays, and a trampoline `⟨0, np, [], Jump n np⟩` takes
  index 0 (`tco_trampoline`). Each kept block has the input's parameters, the input's
  instructions with exception targets renumbered `0 ↦ n`, and either the renumbered
  terminator or, for a self tail call, `Jump n args` with a `RedsCheck 1` appended unless the
  old entry charges first (`tco_block`).
-/

namespace BeamcProofs.Opt.Preserve

open Aeneas Aeneas.Std Result BeamcCore.Opt
open BeamcProofs.Ssa
open BeamcProofs.Opt.Extracted (TailRewrite EntryCharges)
open BeamcProofs.Opt.Extracted.TcoConcrete (TcoConcreteEdit)
open BeamcProofs.Opt.Extracted.RemoveUnreachable (optimizer_remap_term optimizer_remap_instruction)
open BeamcProofs.Opt.Extracted.LiftEdges (remap_jump remap_branch remap_switch)
open BeamcProofs.Opt.FullPassSound.Gvn (verifierDestinations verifierBlockDefinitions)

/-! ### Premises -/

/-- The size bounds of a function: the row budget, the edge-list budget, and the `usize`
headroom of `build_segments`. Nothing checks them at runtime at present (the stage-boundary
`check_size` was reverted); this is an open premise on the output of a growing pass. -/
def SizeOK (f : ssa.SsaFunction) : Prop :=
  RowsFit f.blocks.val ∧ slistCount f.blocks.val < 2 ^ 32 ∧
    f.blocks.val.length + 1 ≤ Usize.max ∧ blockBase f f.blocks.val.length + 1 ≤ Usize.max

/-! ### Terminator classification -/

/-- Input block `b`'s position in the output. -/
def tcoIdx (n b : Nat) : Nat := if b = 0 then n else b

/-- A self tail call that `tco` rewrites: its arguments fit (`fits`, the `rewrite_tail` guard). -/
def selfTail (me : ssa.FuncId) (fits : alloc.vec.Vec ssa.ValId → Bool) : ssa.SsaTerm → Bool
  | .TailCallDirect c a => decide (c = me) && fits a
  | _ => false

/-- The charge appended to a rewritten self tail call. -/
def tailExtra (me : ssa.FuncId) (fits : alloc.vec.Vec ssa.ValId → Bool) (charges : Bool)
    (t : ssa.SsaTerm) : List ssa.SsaInstr :=
  if selfTail me fits t && !charges then [.RedsCheck 1#u32] else []

theorem selfTail_true {me : ssa.FuncId} {fits : alloc.vec.Vec ssa.ValId → Bool} {t : ssa.SsaTerm}
    (h : selfTail me fits t = true) :
    ∃ args, t = .TailCallDirect me args ∧ fits args = true := by
  cases t with
  | TailCallDirect c a =>
    simp only [selfTail, Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨a, by rw [h.1], h.2⟩
  | _ => simp [selfTail] at h

theorem selfTail_remap {me : ssa.FuncId} {fits : alloc.vec.Vec ssa.ValId → Bool}
    {t t' : ssa.SsaTerm} {ids : Slice U32}
    (h : ssa.verify.remap_term t ids = ok t') : selfTail me fits t' = selfTail me fits t := by
  cases t with
  | Jump old args => obtain ⟨_, _, rfl⟩ := remap_jump h; rfl
  | Branch c a aa b ba => obtain ⟨_, _, _, _, rfl⟩ := remap_branch h; rfl
  | Switch v k cs d da => obtain ⟨_, _, rfl, _⟩ := remap_switch h; rfl
  | _ =>
    simp only [ssa.verify.remap_term] at h
    cases Result.ok_injective h
    rfl

theorem tailRewrite_plain {blk out : ssa.SsaBlock} {me : ssa.FuncId} {hd : ssa.BlockId}
    {ch : Bool} {fits : alloc.vec.Vec ssa.ValId → Bool} {cnt : U32}
    (h : TailRewrite blk me hd ch fits cnt out)
    (hs : selfTail me fits blk.term = false) : out = blk := by
  unfold TailRewrite at h
  cases ht : blk.term with
  | TailCallDirect c a =>
    rw [ht] at hs
    have hn : ¬ (c = me ∧ fits a = true) := by
      simp only [selfTail, Bool.and_eq_false_iff, decide_eq_false_iff_not] at hs
      rintro ⟨h1, h2⟩
      rcases hs with hs | hs
      · exact hs h1
      · rw [h2] at hs; cases hs
    simp only [ht, hn, ↓reduceIte] at h
    exact h.2
  | _ => simp only [ht] at h; exact h.2

theorem tailRewrite_self {blk out : ssa.SsaBlock} {me : ssa.FuncId} {hd : ssa.BlockId}
    {ch : Bool} {fits : alloc.vec.Vec ssa.ValId → Bool} {cnt : U32} {args : alloc.vec.Vec ssa.ValId}
    (h : TailRewrite blk me hd ch fits cnt out)
    (ht : blk.term = .TailCallDirect me args) (hf : fits args = true) :
    out.id = blk.id ∧ out.params = blk.params ∧ out.term = .Jump hd args ∧
      out.instrs.val = blk.instrs.val ++ (if ch then [] else [.RedsCheck 1#u32]) := by
  unfold TailRewrite at h
  simp only [ht, hf, and_self, ↓reduceIte] at h
  exact h.2

/-! ### The layout -/

variable {p q : ssa.SsaProgram} {fi : Usize}

theorem tco_len (edit : TcoConcreteEdit p q fi) :
    edit.rewritten.blocks.val.length = edit.original.blocks.val.length + 1 :=
  edit.rewrittenLen.trans edit.relocatedLen

/-- The trampoline. -/
theorem tco_trampoline (edit : TcoConcreteEdit p q fi) :
    ∃ h0 : 0 < edit.rewritten.blocks.val.length,
      edit.rewritten.blocks.val[0] = ⟨0#u32, edit.params, alloc.vec.Vec.new _, .Jump edit.header edit.params⟩ := by
  obtain ⟨cnt, rew, hrew, htr⟩ := edit.blockRewrite 0 _ edit.trampolineRel
  have := tailRewrite_plain htr rfl
  subst this
  exact ⟨(List.getElem?_eq_some_iff.mp hrew).1, (List.getElem?_eq_some_iff.mp hrew).2⟩

/-- **Kept blocks.** Input block `b` at output index `tcoIdx n b`. -/
theorem tco_block (edit : TcoConcreteEdit p q fi) {b : Nat} (hb : b < edit.original.blocks.val.length) :
    ∃ hj : tcoIdx edit.original.blocks.val.length b < edit.rewritten.blocks.val.length,
      (edit.rewritten.blocks.val[tcoIdx edit.original.blocks.val.length b]'hj).params =
        (edit.original.blocks.val[b]'hb).params ∧
      (edit.rewritten.blocks.val[tcoIdx edit.original.blocks.val.length b]'hj).id.val =
        (if b = 0 then edit.original.blocks.val.length else (edit.original.blocks.val[b]'hb).id.val) ∧
      (∃ pre : List ssa.SsaInstr,
        (edit.rewritten.blocks.val[tcoIdx edit.original.blocks.val.length b]'hj).instrs.val =
          pre ++ tailExtra edit.original.id edit.fits edit.charges (edit.original.blocks.val[b]'hb).term ∧
        pre.length = (edit.original.blocks.val[b]'hb).instrs.val.length ∧
        ∀ k (hk : k < (edit.original.blocks.val[b]'hb).instrs.val.length) (hk' : k < pre.length),
          ssa.verify.set_instr_edge ((edit.original.blocks.val[b]'hb).instrs.val[k]'hk)
            edit.map.deref = ok (pre[k]'hk')) ∧
      ((∃ args, (edit.original.blocks.val[b]'hb).term = .TailCallDirect edit.original.id args ∧
          edit.fits args = true ∧
          (edit.rewritten.blocks.val[tcoIdx edit.original.blocks.val.length b]'hj).term =
            .Jump edit.header args) ∨
        (selfTail edit.original.id edit.fits (edit.original.blocks.val[b]'hb).term = false ∧
          ssa.verify.remap_term (edit.original.blocks.val[b]'hb).term edit.map.deref =
            ok (edit.rewritten.blocks.val[tcoIdx edit.original.blocks.val.length b]'hj).term)) := by
  have hfb := List.getElem?_eq_getElem hb
  obtain ⟨rel, hrel, hpar, hlen, hins, hterm⟩ := edit.blockRel b _ hfb
  have hid := edit.relIds b _ rel hfb hrel
  have hrel' : edit.relocated.blocks.val[tcoIdx edit.original.blocks.val.length b]? = some rel := by
    unfold tcoIdx; exact hrel
  obtain ⟨cnt, rew, hrew, htr⟩ := edit.blockRewrite _ rel hrel'
  have hj := (List.getElem?_eq_some_iff.mp hrew).1
  have hg := (List.getElem?_eq_some_iff.mp hrew).2
  rw [optimizer_remap_term] at hterm
  have hpre : ∀ k (hk : k < (edit.original.blocks.val[b]'hb).instrs.val.length)
      (hk' : k < rel.instrs.val.length),
      ssa.verify.set_instr_edge ((edit.original.blocks.val[b]'hb).instrs.val[k]'hk)
        edit.map.deref = ok (rel.instrs.val[k]'hk') := by
    intro k hk hk'
    obtain ⟨oi, ri, hoi, hri, hrun⟩ := hins k hk
    rw [List.getElem?_eq_getElem hk] at hoi
    rw [List.getElem?_eq_getElem hk'] at hri
    cases Option.some.inj hoi
    cases Option.some.inj hri
    rwa [optimizer_remap_instruction] at hrun
  refine ⟨hj, ?_⟩
  rw [hg]
  cases hst : selfTail edit.original.id edit.fits (edit.original.blocks.val[b]'hb).term with
  | true =>
    obtain ⟨args, hfterm, hfit⟩ := selfTail_true hst
    have hrelterm : rel.term = .TailCallDirect edit.original.id args := by
      rw [hfterm] at hterm
      simp only [ssa.verify.remap_term] at hterm
      exact (Result.ok_injective hterm).symm
    obtain ⟨hid', hpar', hterm', hins'⟩ := tailRewrite_self htr hrelterm hfit
    refine ⟨by rw [hpar', hpar], by rw [hid', hid], ⟨rel.instrs.val, ?_, hlen, hpre⟩,
      .inl ⟨args, hfterm, hfit, hterm'⟩⟩
    rw [hins']
    cases edit.charges <;> simp [tailExtra, hst]
  | false =>
    have hrw := tailRewrite_plain htr (by rw [selfTail_remap hterm]; exact hst)
    subst hrw
    exact ⟨hpar, hid, ⟨rew.instrs.val, by simp [tailExtra, hst], hlen, hpre⟩, .inr ⟨rfl, hterm⟩⟩

/-- The renumbering of block targets. -/
theorem tco_map_at (edit : TcoConcreteEdit p q fi) {t : Nat} (ht : t < edit.original.blocks.val.length)
    {u : U32} (hu : edit.map.deref.val[t]? = some u) : u.val = tcoIdx edit.original.blocks.val.length t := by
  obtain ⟨u', hu', hv⟩ := edit.mapAt t ht
  simp only [deref_val] at hu
  rw [hu] at hu'
  cases Option.some.inj hu'
  rw [hv]; rfl

theorem tco_vt (edit : TcoConcreteEdit p q fi) {a : Nat} (ha : a < edit.original.val_types.val.length) :
    ∃ h : a < edit.rewritten.val_types.val.length,
      edit.rewritten.val_types.val[a] = edit.original.val_types.val[a] := by
  have e := (edit.vtPrefix a ha).trans (List.getElem?_eq_getElem ha)
  obtain ⟨h, he⟩ := List.getElem?_eq_some_iff.mp e
  exact ⟨h, he⟩

theorem tcoIdx_lt {n b : Nat} (hb : b < n) : tcoIdx n b < n + 1 := by
  unfold tcoIdx; split <;> omega

/-! ### Edges -/

theorem tco_edgeOK (edit : TcoConcreteEdit p q fi) {y y' : ssa.BlockId} {args : List ssa.ValId}
    (hy : y.val < edit.original.blocks.val.length)
    (hy' : y'.val = tcoIdx edit.original.blocks.val.length y.val)
    (h : EdgeOK edit.original y args) : EdgeOK edit.rewritten y' args := by
  obtain ⟨hj, hpar, -⟩ := tco_block edit hy
  have hj' : y'.val < edit.rewritten.blocks.val.length := hy' ▸ hj
  have hpar' : (edit.rewritten.blocks.val[y'.val]'hj').params =
      (edit.original.blocks.val[y.val]'hy).params := by
    simp only [hy']; exact hpar
  obtain ⟨ht, hlen, hty⟩ := h
  refine ⟨hj', by rw [hpar']; exact hlen, fun k hk hk' => ?_⟩
  have hk'' : k < (edit.original.blocks.val[y.val]'ht).params.val.length := by
    have := hpar'; rw [this] at hk'; exact hk'
  obtain ⟨ha, hp, he⟩ := hty k hk hk''
  obtain ⟨ha', hae⟩ := tco_vt edit ha
  obtain ⟨hp', hpe⟩ := tco_vt edit hp
  have e1 : (edit.rewritten.blocks.val[y'.val]'hj').params.val[k]'hk' =
      (edit.original.blocks.val[y.val]'ht).params.val[k]'hk'' := by
    simp only [hpar']
  refine ⟨ha', by rw [e1]; exact hp', ?_⟩
  simp only [e1]
  rw [hae, hpe]
  exact he

theorem tco_termOK (edit : TcoConcreteEdit p q fi) {t t' : ssa.SsaTerm}
    (run : ssa.verify.remap_term t edit.map.deref = ok t') (h : TermOK edit.original t) :
    TermOK edit.rewritten t' := by
  have kept : ∀ {y y' : ssa.BlockId} {args : List ssa.ValId}, EdgeOK edit.original y args →
      edit.map.deref.val[y.val]? = some y' → EdgeOK edit.rewritten y' args :=
    fun he hid => tco_edgeOK edit he.1 (tco_map_at edit he.1 hid) he
  cases t with
  | Jump old args =>
    obtain ⟨new, hid, rfl⟩ := remap_jump run
    exact kept h hid
  | Branch c a aa b ba =>
    obtain ⟨na, nb, ha, hb, rfl⟩ := remap_branch run
    obtain ⟨⟨hc, hcb⟩, ea, eb⟩ := h
    obtain ⟨hc', hce⟩ := tco_vt edit hc
    exact ⟨⟨hc', by rw [hce]; exact hcb⟩, kept ea ha, kept eb hb⟩
  | Switch v k cases d da =>
    obtain ⟨updated, nd, rfl, hd, hlen, hcases⟩ := remap_switch run
    obtain ⟨hcs, hdef⟩ := h
    refine ⟨fun c hc => ?_, kept hdef hd⟩
    obtain ⟨i, hi', rfl⟩ := List.getElem_of_mem hc
    have hi : i < cases.val.length := by omega
    obtain ⟨rw', hrw, hrel, hid⟩ := hcases i _ (List.getElem?_eq_getElem hi)
    rw [List.getElem?_eq_getElem hi'] at hrw
    cases Option.some.inj hrw
    have hargs : (updated.val[i]'hi').args = (cases.val[i]'hi).args := by rw [hrel]
    rw [hargs]
    exact kept (hcs _ (List.getElem_mem hi)) hid
  | _ =>
    simp only [ssa.verify.remap_term] at run
    cases Result.ok_injective run
    trivial

/-- A rewritten self tail call's `Jump n args` fits: `rewrite_tail` only rewrites a call whose
arguments pass the verifier's own `check_args_types` against the header's parameters. -/
theorem rewritten_tail_fits (edit : TcoConcreteEdit p q fi) {args : alloc.vec.Vec ssa.ValId}
    (hfit : edit.fits args = true) :
    EdgeOK edit.rewritten edit.header args.val := by
  rw [edit.fitsEq] at hfit
  unfold Extracted.headerFits at hfit
  split at hfit
  · rename_i hb
    have hcheck := check_args_types_ok _ _ _ (Extracted.TailFits.check hfit)
    simp only [deref_val] at hcheck
    obtain ⟨hlen, htypes⟩ := hcheck
    have hbG : edit.header.val < edit.rewritten.blocks.val.length := by
      rw [edit.rewrittenLen]; exact hb
    obtain ⟨cnt, rew, hrew, htr⟩ := edit.blockRewrite _ _ (List.getElem?_eq_getElem hb)
    have hpar : rew.params = (edit.relocated.blocks.val[edit.header.val]'hb).params := by
      unfold TailRewrite at htr
      split at htr
      · split at htr
        · exact htr.2.2.1
        · rw [htr.2]
      · rw [htr.2]
    have hrewEq : edit.rewritten.blocks.val[edit.header.val]'hbG = rew :=
      (List.getElem?_eq_some_iff.mp hrew).2
    have hvt := edit.vtEq
    refine ⟨hbG, by rw [hrewEq, hpar]; exact hlen, fun k hk hk' => ?_⟩
    have hk'' : k < (edit.relocated.blocks.val[edit.header.val]'hb).params.val.length := by
      rw [← hpar, ← hrewEq]; exact hk'
    obtain ⟨ha, hp, he⟩ := htypes k hk hk''
    have ep : (edit.rewritten.blocks.val[edit.header.val]'hbG).params.val[k]'hk' =
        (edit.relocated.blocks.val[edit.header.val]'hb).params.val[k]'hk'' := by
      simp only [hrewEq, hpar]
    refine ⟨by rw [hvt]; exact ha, by rw [ep, hvt]; exact hp, ?_⟩
    simp only [ep, hvt]
    exact he
  · cases hfit

theorem tco_excOK (edit : TcoConcreteEdit p q fi) {ins ins' : ssa.SsaInstr}
    (run : ssa.verify.set_instr_edge ins edit.map.deref = ok ins') (h : ExcOK edit.original ins) :
    ExcOK edit.rewritten ins' := by
  intro t' he'
  obtain ⟨_, hnone, hsome, _⟩ := set_edge_facts run
  cases hfe : edgeOf ins with
  | none => rw [hnone hfe, hfe] at he'; cases he'
  | some t =>
    obtain ⟨t'', he'', hid⟩ := hsome t hfe
    rw [he'] at he''
    cases he''
    obtain ⟨htn, hp⟩ := h t hfe
    have hv := tco_map_at edit htn hid
    obtain ⟨hj, hpar, -⟩ := tco_block edit htn
    have hj' : t'.val < edit.rewritten.blocks.val.length := hv ▸ hj
    refine ⟨hj', ?_⟩
    have : (edit.rewritten.blocks.val[t'.val]'hj').params = (edit.original.blocks.val[t.val]'htn).params := by
      simp only [hv]; exact hpar
    rw [this]; exact hp

theorem tailExtra_excOK (edit : TcoConcreteEdit p q fi) {t : ssa.SsaTerm} {ins : ssa.SsaInstr}
    (h : ins ∈ tailExtra edit.original.id edit.fits edit.charges t) : ExcOK edit.rewritten ins := by
  unfold tailExtra at h
  split at h
  · simp at h; subst h; intro t he; cases he
  · cases h

theorem tailExtra_edge {me : ssa.FuncId} {fits : alloc.vec.Vec ssa.ValId → Bool} {ch : Bool}
    {t : ssa.SsaTerm} {ins : ssa.SsaInstr}
    (h : ins ∈ tailExtra me fits ch t) : edgeOf ins = none := by
  unfold tailExtra at h
  split at h
  · simp at h; subst h; rfl
  · cases h

/-- Output index `j ≥ 1` holds input block `tcoInv n j`. -/
def tcoInv (n j : Nat) : Nat := if j = n then 0 else j

theorem tcoIdx_inv {n j : Nat} (h1 : 1 ≤ j) (h2 : j ≤ n) : tcoIdx n (tcoInv n j) = j ∧ tcoInv n j < n := by
  unfold tcoIdx tcoInv
  by_cases e : j = n
  · subst e; simp; omega
  · simp [e]; omega

/-- The input instruction under an output instruction of a kept block. -/
theorem tco_instr_edge (edit : TcoConcreteEdit p q fi) {ins ins' : ssa.SsaInstr}
    (run : ssa.verify.set_instr_edge ins edit.map.deref = ok ins') {t' : ssa.BlockId}
    (he : edgeOf ins' = some t') :
    ∃ t, edgeOf ins = some t ∧ edit.map.deref.val[t.val]? = some t' := by
  obtain ⟨_, hnone, hsome, _⟩ := set_edge_facts run
  cases hfe : edgeOf ins with
  | none => rw [hnone hfe, hfe] at he; cases he
  | some t =>
    obtain ⟨t'', he'', hid⟩ := hsome t hfe
    rw [he] at he''
    cases he''
    exact ⟨t, rfl, hid⟩

theorem tco_mapped_lt (edit : TcoConcreteEdit p q fi) {t : ssa.BlockId} {t' : U32}
    (hid : edit.map.deref.val[t.val]? = some t') : t.val < edit.original.blocks.val.length := by
  have := (List.getElem?_eq_some_iff.mp hid).1
  simp only [deref_val] at this
  rw [edit.mapLen] at this
  exact this

/-! ### Structure -/

theorem tco_struct (edit : TcoConcreteEdit p q fi) (hs : StructOK edit.original) :
    StructOK edit.rewritten := by
  have hlenG := tco_len edit
  obtain ⟨h00, htramp⟩ := tco_trampoline edit
  obtain ⟨⟨h0, hids, hpar, hptl, hty⟩, hblocks⟩ := hs
  have hvt := edit.vtPrefix
  have hentry : edit.original.blocks.val[0]'h0 = edit.origEntry :=
    (List.getElem?_eq_some_iff.mp edit.origEntryAt).2
  -- the trampoline's jump fits
  have trampOK : EdgeOK edit.rewritten edit.header edit.params.val := by
    obtain ⟨hj, hparN, -⟩ := tco_block edit h0
    have hjn : tcoIdx edit.original.blocks.val.length 0 = edit.header.val := by
      simp [tcoIdx, edit.headerVal]
    have hj' : edit.header.val < edit.rewritten.blocks.val.length := hjn ▸ hj
    have hparN' : (edit.rewritten.blocks.val[edit.header.val]'hj').params = edit.origEntry.params := by
      rw [← hentry]; simp only [← hjn]; exact hparN
    refine ⟨hj', by rw [hparN', edit.paramsLen], fun k hk hk' => ?_⟩
    have hk2 : k < edit.origEntry.params.val.length := by rw [← hparN']; exact hk'
    have hk0 : k < (edit.original.blocks.val[0]'h0).params.val.length := by rw [hentry]; exact hk2
    have hkt : k < edit.original.param_types.val.length := by
      have := hptl; rw [← hpar] at this; omega
    obtain ⟨hw, _⟩ := hty k hk0 hkt
    have hw' : (edit.origEntry.params.val[k]'hk2).val < edit.original.val_types.val.length := by
      have : (edit.original.blocks.val[0]'h0).params.val[k]'hk0 = edit.origEntry.params.val[k]'hk2 := by
        simp only [hentry]
      rw [← this]; exact hw
    have hnp := edit.npTypes k _ _ (List.getElem?_eq_getElem hk) (List.getElem?_eq_getElem hk2) hw'
    obtain ⟨hw2, hwe⟩ := tco_vt edit hw'
    have hnp' := hnp.trans (List.getElem?_eq_getElem hw')
    obtain ⟨hv, hve⟩ := List.getElem?_eq_some_iff.mp hnp'
    have e1 : (edit.rewritten.blocks.val[edit.header.val]'hj').params.val[k]'hk' =
        edit.origEntry.params.val[k]'hk2 := by simp only [hparN']
    refine ⟨hv, by rw [e1]; exact hw2, ?_⟩
    simp only [e1]
    rw [hve, hwe]
  refine ⟨⟨h00, fun j hj => ?_, ?_, ?_, ?_⟩, fun j hj => ?_⟩
  · -- ids
    by_cases hj0 : j = 0
    · subst hj0; simp only [htramp]; rfl
    · obtain ⟨e, hbn⟩ := tcoIdx_inv (n := edit.original.blocks.val.length) (j := j) (by omega)
        (by omega)
      obtain ⟨hj', -, hid, -⟩ := tco_block edit hbn
      have : (edit.rewritten.blocks.val[j]'hj).id.val =
          (edit.rewritten.blocks.val[tcoIdx edit.original.blocks.val.length
            (tcoInv edit.original.blocks.val.length j)]'hj').id.val := by simp only [e]
      rw [this, hid]
      split
      · rename_i h0'
        rw [← e, h0']; rfl
      · rename_i h0'
        rw [hids _ hbn]
        unfold tcoInv at h0' ⊢
        split <;> simp_all
  · simp only [htramp]
    rw [edit.metaArity, edit.paramsLen, ← (List.getElem?_eq_some_iff.mp edit.origEntryAt).2]
    exact hpar
  · rw [edit.metaParamTypes, edit.metaArity]; exact hptl
  · intro k hk hk'
    simp only [htramp] at hk ⊢
    have hk2 : k < edit.origEntry.params.val.length := by rw [← edit.paramsLen]; exact hk
    have hk0 : k < (edit.original.blocks.val[0]'h0).params.val.length := by rw [hentry]; exact hk2
    have hkt : k < edit.original.param_types.val.length := by rw [← edit.metaParamTypes]; exact hk'
    obtain ⟨hw0, hwe0⟩ := hty k hk0 hkt
    have e0 : (edit.original.blocks.val[0]'h0).params.val[k]'hk0 = edit.origEntry.params.val[k]'hk2 := by
      simp only [hentry]
    have hw : (edit.origEntry.params.val[k]'hk2).val < edit.original.val_types.val.length := e0 ▸ hw0
    have hwe : edit.original.val_types.val[(edit.origEntry.params.val[k]'hk2).val]'hw =
        edit.original.param_types.val[k]'hkt := by
      simp only [← e0]; exact hwe0
    have hnp := (edit.npTypes k _ _ (List.getElem?_eq_getElem hk) (List.getElem?_eq_getElem hk2) hw).trans
      (List.getElem?_eq_getElem hw)
    obtain ⟨hv, hve⟩ := List.getElem?_eq_some_iff.mp hnp
    refine ⟨hv, ?_⟩
    rw [hve, hwe]
    simp only [edit.metaParamTypes]
  · -- blocks
    by_cases hj0 : j = 0
    · subst hj0
      simp only [htramp]
      exact ⟨trampOK, fun i hi => by simp at hi⟩
    · obtain ⟨e, hbn⟩ := tcoIdx_inv (n := edit.original.blocks.val.length) (j := j) (by omega)
        (by omega)
      generalize hb : tcoInv edit.original.blocks.val.length j = b at e hbn
      subst e
      obtain ⟨hj', -, -, ⟨pre, hins, hplen, hpre⟩, hterm⟩ := tco_block edit hbn
      refine ⟨?_, fun i hi => ?_⟩
      · rcases hterm with ⟨args, -, hfit, hgt⟩ | ⟨_, hrun⟩
        · rw [hgt]; exact rewritten_tail_fits edit hfit
        · exact tco_termOK edit hrun (hblocks b hbn).1
      · have hmem : (edit.rewritten.blocks.val[tcoIdx edit.original.blocks.val.length b]'hj).instrs.val[i] ∈
            pre ++ tailExtra edit.original.id edit.fits edit.charges (edit.original.blocks.val[b]'hbn).term := by
          rw [← hins]; exact List.getElem_mem hi
        by_cases hip : i < pre.length
        · have e2 : (edit.rewritten.blocks.val[tcoIdx edit.original.blocks.val.length b]'hj).instrs.val[i] = pre[i]'hip := by
            simp only [hins, List.getElem_append_left hip]
          rw [e2]
          exact tco_excOK edit (hpre i (by omega) hip) ((hblocks b hbn).2 i (by omega))
        · have e2 : (edit.rewritten.blocks.val[tcoIdx edit.original.blocks.val.length b]'hj).instrs.val[i] ∈
              tailExtra edit.original.id edit.fits edit.charges (edit.original.blocks.val[b]'hbn).term := by
            rcases List.mem_append.mp hmem with h | h
            · simp only [hins, List.getElem_append_right (by omega : pre.length ≤ i)]
              exact List.getElem_mem _
            · exact h
          exact tailExtra_excOK edit e2

/-! ### Lists over the output blocks -/

/-- Output blocks as a list: the trampoline, input blocks `1 … n-1`, then the old entry. -/
theorem tco_map {β : Type} (edit : TcoConcreteEdit p q fi) (F : ssa.SsaBlock → β)
    (Φ : ssa.SsaBlock → β)
    (hF : ∀ b (hb : b < edit.original.blocks.val.length)
      (hj : tcoIdx edit.original.blocks.val.length b < edit.rewritten.blocks.val.length),
      F (edit.rewritten.blocks.val[tcoIdx edit.original.blocks.val.length b]'hj) =
        Φ (edit.original.blocks.val[b]'hb))
    (h0 : 0 < edit.original.blocks.val.length) (hg0 : 0 < edit.rewritten.blocks.val.length) :
    edit.rewritten.blocks.val.map F =
      F (edit.rewritten.blocks.val[0]'hg0) ::
        ((edit.original.blocks.val.drop 1).map Φ ++ [Φ (edit.original.blocks.val[0]'h0)]) := by
  have hlen := tco_len edit
  apply List.ext_getElem
  · simp; omega
  intro j h1 h2
  rw [List.getElem_map]
  rcases j with _ | k
  · rfl
  · rw [List.getElem_cons_succ]
    have hk : k + 1 < edit.rewritten.blocks.val.length := by simpa using h1
    by_cases hkn : k + 1 < edit.original.blocks.val.length
    · rw [List.getElem_append_left (by simp; omega), List.getElem_map, List.getElem_drop]
      have := hF (k + 1) (by omega) (by simp [tcoIdx]; omega)
      simp only [tcoIdx, Nat.add_one_ne_zero, ↓reduceIte] at this
      rw [this]
      congr 2
      omega
    · have hkeq : k + 1 = edit.original.blocks.val.length := by omega
      rw [List.getElem_append_right (by simp; omega)]
      have := hF 0 h0 (by simp [tcoIdx]; omega)
      simp only [tcoIdx, ↓reduceIte] at this
      simp only [List.length_map, List.length_drop, List.getElem_singleton]
      simp only [hkeq]
      exact this

theorem tco_entry_split (edit : TcoConcreteEdit p q fi) (h0 : 0 < edit.original.blocks.val.length) :
    edit.original.blocks.val = edit.original.blocks.val[0]'h0 :: edit.original.blocks.val.drop 1 := by
  conv_lhs => rw [← List.take_append_drop 1 edit.original.blocks.val]
  rw [List.take_one, List.head?_eq_getElem?, List.getElem?_eq_getElem h0]
  rfl

/-! ### Definitions -/

theorem tailExtra_dests {me : ssa.FuncId} {fits : alloc.vec.Vec ssa.ValId → Bool} {ch : Bool}
    {t : ssa.SsaTerm} :
    (tailExtra me fits ch t).flatMap verifierDestinations = [] := by
  unfold tailExtra; split <;> rfl

theorem tco_defs_block (edit : TcoConcreteEdit p q fi) {b : Nat}
    (hb : b < edit.original.blocks.val.length)
    (hj : tcoIdx edit.original.blocks.val.length b < edit.rewritten.blocks.val.length) :
    verifierBlockDefinitions (edit.rewritten.blocks.val[tcoIdx edit.original.blocks.val.length b]'hj) =
      verifierBlockDefinitions (edit.original.blocks.val[b]'hb) := by
  obtain ⟨_, hpar, -, ⟨pre, hins, hplen, hpre⟩, -⟩ := tco_block edit hb
  unfold verifierBlockDefinitions
  rw [hpar, hins, List.flatMap_append, tailExtra_dests, List.append_nil]
  congr 1
  apply flatMap_congr_map
  apply List.ext_getElem (by simp [hplen])
  intro x h1 h2
  simp only [List.getElem_map]
  exact set_edge_dests (hpre x (by simpa using h2) (by simpa using h1))

/-- The output defines the fresh parameters and the input's definitions. -/
theorem tco_defs_perm (edit : TcoConcreteEdit p q fi) (h0 : 0 < edit.original.blocks.val.length) :
    (edit.rewritten.blocks.val.flatMap verifierBlockDefinitions).Perm
      (edit.params.val ++ edit.original.blocks.val.flatMap verifierBlockDefinitions) := by
  obtain ⟨hg0, htramp⟩ := tco_trampoline edit
  have hm := tco_map edit verifierBlockDefinitions verifierBlockDefinitions
    (fun b hb hj => tco_defs_block edit hb hj) h0 hg0
  have e1 : edit.rewritten.blocks.val.flatMap verifierBlockDefinitions =
      (verifierBlockDefinitions (edit.rewritten.blocks.val[0]'hg0) ::
        ((edit.original.blocks.val.drop 1).map verifierBlockDefinitions ++
          [verifierBlockDefinitions (edit.original.blocks.val[0]'h0)])).flatMap id := by
    apply flatMap_congr_map
    rw [hm, List.map_id]
  have e2 : ((edit.original.blocks.val.drop 1).map verifierBlockDefinitions).flatMap id =
      (edit.original.blocks.val.drop 1).flatMap verifierBlockDefinitions := by
    apply flatMap_congr_map; rw [List.map_id]
  rw [e1]
  simp only [List.flatMap_cons, List.flatMap_append, e2, List.flatMap_nil, id, List.append_nil]
  rw [htramp]
  conv_rhs => rw [tco_entry_split edit h0]
  simp only [verifierBlockDefinitions, List.flatMap_cons]
  simpa [List.append_assoc] using
    (List.perm_append_comm (l₁ := (edit.original.blocks.val.drop 1).flatMap verifierBlockDefinitions)
      (l₂ := (edit.original.blocks.val[0]'h0).params.val ++
        (edit.original.blocks.val[0]'h0).instrs.val.flatMap
          BeamcProofs.Opt.FullPassSound.Gvn.verifierDestinations)).append_left edit.params.val

/-! ### Segment offsets and block bases -/

theorem tailExtra_segOffset {me : ssa.FuncId} {fits : alloc.vec.Vec ssa.ValId → Bool} {ch : Bool}
    {t : ssa.SsaTerm} (k : Nat) :
    segOffset (tailExtra me fits ch t) k = 0 := by
  unfold tailExtra; split
  · cases k <;> simp [segOffset, segEdgeCount, edgeOf]
  · simp [segOffset]

/-- Segment offsets of a kept block are the input's, including at the end (the appended
`RedsCheck` carries no edge). -/
theorem tco_segOffset (edit : TcoConcreteEdit p q fi) {b : Nat}
    (hb : b < edit.original.blocks.val.length)
    (hj : tcoIdx edit.original.blocks.val.length b < edit.rewritten.blocks.val.length) :
    (∀ k, k ≤ (edit.original.blocks.val[b]'hb).instrs.val.length →
      segOffset (edit.rewritten.blocks.val[tcoIdx edit.original.blocks.val.length b]'hj).instrs.val k =
        segOffset (edit.original.blocks.val[b]'hb).instrs.val k) ∧
    segOffset (edit.rewritten.blocks.val[tcoIdx edit.original.blocks.val.length b]'hj).instrs.val
        (edit.rewritten.blocks.val[tcoIdx edit.original.blocks.val.length b]'hj).instrs.val.length =
      segOffset (edit.original.blocks.val[b]'hb).instrs.val
        (edit.original.blocks.val[b]'hb).instrs.val.length := by
  obtain ⟨_, -, -, ⟨pre, hins, hplen, hpre⟩, -⟩ := tco_block edit hb
  have hm : pre.map segEdgeCount = (edit.original.blocks.val[b]'hb).instrs.val.map segEdgeCount := by
    apply List.ext_getElem (by simp [hplen])
    intro x h1 h2
    simp only [List.getElem_map]
    exact segEdgeCount_set (hpre x (by simpa using h2) (by simpa using h1))
  have hpk : ∀ k, segOffset pre k = segOffset (edit.original.blocks.val[b]'hb).instrs.val k := by
    intro k; unfold segOffset; rw [List.map_take, List.map_take, hm]
  refine ⟨fun k hk => ?_, ?_⟩
  · rw [hins, segOffset_append_left (by omega), hpk]
  · rw [hins, List.length_append, segOffset_append, tailExtra_segOffset, hpk, hplen]
    rfl

theorem tco_bsc (edit : TcoConcreteEdit p q fi) {b : Nat}
    (hb : b < edit.original.blocks.val.length)
    (hj : tcoIdx edit.original.blocks.val.length b < edit.rewritten.blocks.val.length) :
    blockSegCount (edit.rewritten.blocks.val[tcoIdx edit.original.blocks.val.length b]'hj) =
      blockSegCount (edit.original.blocks.val[b]'hb) := by
  unfold blockSegCount
  rw [(tco_segOffset edit hb hj).2]

theorem tco_blockBase_zero (edit : TcoConcreteEdit p q fi) : blockBase edit.rewritten 0 = 0 :=
  blockBase_zero _

/-- Block bases: output block `j ∈ [1, n]` starts one segment later than input block `j`
less the old entry's segments. -/
theorem tco_blockBase (edit : TcoConcreteEdit p q fi) {j : Nat} (h1 : 1 ≤ j)
    (h2 : j ≤ edit.original.blocks.val.length) (h0 : 0 < edit.original.blocks.val.length) :
    blockBase edit.rewritten j + blockSegCount (edit.original.blocks.val[0]'h0) =
      blockBase edit.original j + 1 := by
  obtain ⟨hg0, htramp⟩ := tco_trampoline edit
  have hm := tco_map edit blockSegCount blockSegCount (fun b hb hj => tco_bsc edit hb hj) h0 hg0
  have ht : blockSegCount (edit.rewritten.blocks.val[0]'hg0) = 1 := by
    rw [htramp]; simp [blockSegCount, segOffset]
  have hf : edit.original.blocks.val.map blockSegCount =
      blockSegCount (edit.original.blocks.val[0]'h0) ::
        (edit.original.blocks.val.drop 1).map blockSegCount := by
    conv_lhs => rw [tco_entry_split edit h0]
    rfl
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
  unfold blockBase
  rw [List.map_take, List.map_take, hm, hf, ht, List.take_succ_cons, List.take_succ_cons,
    List.take_append_of_le_length (by simp; omega)]
  simp only [List.sum_cons]
  omega

/-- The node map from output segments to input segments. -/
noncomputable def tcoNode (edit : TcoConcreteEdit p q fi) (x : Nat) : Nat :=
  if blockBase edit.rewritten edit.original.blocks.val.length ≤ x then
    x - blockBase edit.rewritten edit.original.blocks.val.length
  else x + ((edit.original.blocks.val[0]?).map blockSegCount).getD 0 - 1

theorem tcoNode_eq (edit : TcoConcreteEdit p q fi) {b : Nat}
    (hb : b < edit.original.blocks.val.length) {s : Nat}
    (hs : s ≤ segOffset (edit.original.blocks.val[b]'hb).instrs.val
      (edit.original.blocks.val[b]'hb).instrs.val.length) :
    tcoNode edit (blockBase edit.rewritten (tcoIdx edit.original.blocks.val.length b) + s) =
      blockBase edit.original b + s := by
  have h0 : 0 < edit.original.blocks.val.length := by omega
  have hc0 : ((edit.original.blocks.val[0]?).map blockSegCount).getD 0 =
      blockSegCount (edit.original.blocks.val[0]'h0) := by
    simp [List.getElem?_eq_getElem h0]
  unfold tcoNode
  rw [hc0]
  by_cases hb0 : b = 0
  · subst hb0
    simp only [tcoIdx, ↓reduceIte, blockBase_zero]
    rw [if_pos (by omega)]
    omega
  · have hidx : tcoIdx edit.original.blocks.val.length b = b := by simp [tcoIdx, hb0]
    rw [hidx]
    have hbg : b < edit.rewritten.blocks.val.length := by rw [tco_len edit]; omega
    have hsucc := blockBase_succ hbg
    have hbsc : blockSegCount (edit.rewritten.blocks.val[b]'hbg) =
        blockSegCount (edit.original.blocks.val[b]'hb) := by
      have := tco_bsc edit hb (by rw [hidx]; exact hbg)
      simp only [hidx] at this
      exact this
    have hmono := blockBase_mono (f := edit.rewritten) (show b + 1 ≤ edit.original.blocks.val.length by omega)
    have hgb := tco_blockBase edit (j := b) (by omega) (by omega) h0
    unfold blockSegCount at hbsc
    rw [if_neg (by unfold blockSegCount at hsucc; omega)]
    omega

end BeamcProofs.Opt.Preserve
