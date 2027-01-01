import BeamcProofs.SsaSym.RawFlow
import BeamcProofs.Opt.Extracted.SinkReads

/-!
# EXC-RAW: what `raw_flow_ok` accepts is a `RawFlow` (the part that reads no extracted code)

`R` is the checker's array (`raw_vals`). It need not be shown complete: that it marks each
`GetException`'s third result and that every edge passes a marked value exactly to a marked parameter
(`raw_edge_ok`) already give `RawId f v → R v`. That it marks nothing else (`sound`) is the invariant of
`raw_vals`'s loops.
-/

namespace BeamcProofs.CertCheck.RawFlowSound

open Aeneas Aeneas.Std
open BeamcCore.Opt
open BeamcProofs.SsaSym.Ext
open BeamcProofs.Opt.Extracted.SinkLayout (UniqueDefs Defines)
open BeamcProofs.Opt.FullPassSound.Gvn (verifierDestinations verifierInstructionUses verifierTerminatorUses)

/-- What a row reads is what `instr_uses` lists (`verifierInstructionUses_eq`). -/
theorem symOperands_uses (ins : ssa.SsaInstr) :
    BeamcProofs.SsaSym.Ext.symOperands ins = verifierInstructionUses ins := by
  cases ins
  case RecvWait t e => cases t <;> rfl
  all_goals rfl

/-- What `raw_term_ok` reads of a terminator without edges is what `term_uses` lists. -/
theorem termReads_uses {t : ssa.SsaTerm} (hj : ∀ b a, t ≠ .Jump b a)
    (hb : ∀ c b1 a1 b2 a2, t ≠ .Branch c b1 a1 b2 a2)
    (hs : ∀ v k c d a, t ≠ .Switch v k c d a) : termReads t = verifierTerminatorUses t := by
  cases t
  case Jump => exact absurd rfl (hj _ _)
  case Branch => exact absurd rfl (hb _ _ _ _ _)
  case Switch => exact absurd rfl (hs _ _ _ _ _)
  all_goals rfl

/-- What the checks of `raw_flow_ok` say of its array. -/
structure RawChecked (f : ssa.SsaFunction) (R : ssa.ValId → Prop) : Prop where
  get : ∀ blk ∈ f.blocks.val, ∀ ds ar x, .Prim ds .GetException ar x ∈ blk.instrs.val →
    ∀ v, ds.val[2]? = some v → R v
  sound : ∀ v, R v → RawId f v
  edge : ∀ blk ∈ f.blocks.val, ∀ (tb : ssa.BlockId) us tblk, EdgeArgs blk.term tb us →
    f.blocks.val[tb.val]? = some tblk → ∀ (q : Nat) u p, us[q]? = some u → tblk.params.val[q]? = some p →
    (R u ↔ R p)
  row : ∀ blk ∈ f.blocks.val, ∀ ins ∈ blk.instrs.val, (∀ d a x, ins ≠ .Prim d .ReRaise a x) →
    ∀ u ∈ BeamcProofs.SsaSym.Ext.symOperands ins, ¬ R u
  term : ∀ blk ∈ f.blocks.val, ∀ u ∈ termReads blk.term, ¬ R u
  entry : ∀ blk0, f.blocks.val[0]? = some blk0 → ∀ p ∈ blk0.params.val, ¬ R p
  reraise : ∀ blk ∈ f.blocks.val, ∀ d a x, .Prim d .ReRaise a x ∈ blk.instrs.val →
    ∃ t r, a.val = [t, r] ∧ R t ∧ ¬ R r ∧ BeamcProofs.SsaSym.TyIs f t .Term ∧ BeamcProofs.SsaSym.TyIs f r .Term
  updateRecord : ∀ blk ∈ f.blocks.val, ∀ d sz idxs ip a x,
    .Prim d (.UpdateRecord sz idxs ip) a x ∈ blk.instrs.val →
    a.val.length = 1 + idxs.val.length ∧ (∀ i ∈ idxs.val, i.val < sz.val) ∧
      BeamcProofs.SsaSym.AllTy f a.val .Term
  bsCreateBin : ∀ blk ∈ f.blocks.val, ∀ d u segs a x,
    .Prim d (.BsCreateBin u segs) a x ∈ blk.instrs.val →
    a.val.length = BeamcProofs.SsaSym.Ext.bsCreateBinSsaArity segs.val ∧
      BeamcProofs.SsaSym.AllTy f a.val .Term
  raise : ∀ blk ∈ f.blocks.val, ∀ d cls a x, .Prim d (.Raise cls) a x ∈ blk.instrs.val →
    ∃ r, a.val = [r] ∧ ¬ R r ∧ BeamcProofs.SsaSym.TyIs f r .Term

/-- The array marks exactly the marked ids. -/
theorem RawChecked.iff {f : ssa.SsaFunction} {R : ssa.ValId → Prop} (c : RawChecked f R) (v : ssa.ValId) :
    RawId f v ↔ R v := by
  refine ⟨fun r => ?_, c.sound v⟩
  induction r with
  | get hb hi hv => exact c.get _ hb _ _ _ hi _ hv
  | param hb he ht hu hp _ ih => exact (c.edge _ hb _ _ _ he ht _ _ _ hu hp).mp ih

/-- A marked id is no other row's result: each value has one definition. -/
theorem rawId_dst {f : ssa.SsaFunction} (uniq : UniqueDefs f) {blk : ssa.SsaBlock} (hb : blk ∈ f.blocks.val)
    {ins : ssa.SsaInstr} (hi : ins ∈ blk.instrs.val) (ne : ∀ d a x, ins ≠ .Prim d .GetException a x)
    {v : ssa.ValId} (hv : v ∈ verifierDestinations ins) : ¬ RawId f v := by
  obtain ⟨b, hb'⟩ := List.getElem?_of_mem hb
  obtain ⟨k, hk⟩ := List.getElem?_of_mem hi
  have here : Defines f v b (some k) := ⟨blk, ins, hb', hk, hv⟩
  intro r
  cases r with
  | @get blk2 ds ar x _ hb2 hi2 hv2 =>
    obtain ⟨b2, hb2'⟩ := List.getElem?_of_mem hb2
    obtain ⟨k2, hk2⟩ := List.getElem?_of_mem hi2
    have there : Defines f v b2 (some k2) := ⟨blk2, _, hb2', hk2, List.mem_of_getElem? hv2⟩
    obtain ⟨eb, ek⟩ := Defines.unique uniq here there
    cases ek
    subst eb
    obtain rfl := Option.some.inj (hb'.symm.trans hb2')
    exact ne _ _ _ (Option.some.inj (hk.symm.trans hk2))
  | param _ _ ht _ hp _ =>
    have there : Defines f v _ none := ⟨_, ht, List.mem_of_getElem? hp⟩
    cases (Defines.unique uniq here there).2

/-- **`RawFlow` from the checks.** -/
theorem RawChecked.flow {f : ssa.SsaFunction} {R : ssa.ValId → Prop} (c : RawChecked f R) (uniq : UniqueDefs f) :
    RawFlow f where
  row blk hb ins hi ne u hu r := c.row blk hb ins hi ne u hu ((c.iff u).mp r)
  dst _ hb _ hi ne _ hv := rawId_dst uniq hb hi ne hv
  term blk hb u hu r := c.term blk hb u hu ((c.iff u).mp r)
  edge blk hb tb us tblk he ht q u p hu hp := by
    rw [c.iff u, c.iff p]
    exact c.edge blk hb tb us tblk he ht q u p hu hp
  entry blk0 h0 p hp r := c.entry blk0 h0 p hp ((c.iff p).mp r)
  reraise blk hb d a x hi := by
    obtain ⟨t, r, e, ht, hr, ty⟩ := c.reraise blk hb d a x hi
    exact ⟨t, r, e, (c.iff t).mpr ht, fun h => hr ((c.iff r).mp h), ty⟩
  updateRecord := c.updateRecord
  bsCreateBin := c.bsCreateBin
  raise blk hb d cls a x hi := by
    obtain ⟨r, e, hr, ty⟩ := c.raise blk hb d cls a x hi
    exact ⟨r, e, fun h => hr ((c.iff r).mp h), ty⟩

end BeamcProofs.CertCheck.RawFlowSound
