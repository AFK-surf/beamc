/-
L1 Ext port: the placement `In` (the points of `u`'s code) and the fresh slots `F` (slots of values
at or above `f`'s value count), and the chain facts on them: a chain's temporaries are fresh, its
points and failure target lie in the placement, its wide row reads no fresh slot.
-/
import BeamcProofs.Sim.SsaToMach.LowerRtSplitWideCodeExt
import BeamcProofs.Sim.SsaToMach.LowerRtSplitWideScrub

namespace BeamcProofs.Sim.SsaToMach.LowerRtSplitWide.PointsExt

open Aeneas Aeneas.Std Result BeamcCore.Opt BeamcCore.LowerRt
open BeamcProofs.Spec BeamcProofs.Spec.FullSsa
open BeamcProofs.Opt.Extracted.CoreToFullSsa
open BeamcProofs.Opt.Extracted.CoreToFullSsa.Internal
open BeamcProofs.Opt.Extracted.Pipeline (replaceFunction)
open Outer Pad Rows3 Congr Twin Sites LinkCongr ProgramLevel Dispatch Step Chain Chains Code

variable {p : ssa.SsaProgram} {sl : Usize} {f g u : ssa.SsaFunction}

/-- **The placement**: the points of `u`'s code. -/
def In (p : ssa.SsaProgram) (sl : Usize) (u : ssa.SsaFunction) (pt : FullMachine.Point) : Prop :=
  ∃ base, (u, base) ∈ moduleLayout (replaceFunction p sl u) pt.modAtom ∧ base ≤ pt.pc ∧
    pt.pc < blockPc u base u.blocks.val.length

/-- **The fresh slots**: slots of values at or above `f`'s value count. -/
def F (f g : ssa.SsaFunction) (r : Nat) : Prop :=
  ∃ eb, g.blocks.val.head? = some eb ∧ ∃ v : ssa.ValId,
    r = BeamcProofs.Opt.Extracted.CoreToFullSsa.slot eb.params.val v ∧ f.val_types.val.length ≤ v.val

/-- A value below `f`'s value count has no fresh slot. -/
theorem not_F {eb : ssa.SsaBlock} (heb : g.blocks.val.head? = some eb) {v : ssa.ValId}
    (lt : v.val < f.val_types.val.length) :
    ¬ F f g (BeamcProofs.Opt.Extracted.CoreToFullSsa.slot eb.params.val v) := by
  rintro ⟨eb', heb', w, e, le⟩
  obtain rfl : eb = eb' := Option.some.inj (heb.symm.trans heb')
  have := slot_injective eb.params.val e
  subst this
  omega

theorem placed_u (s : Setup p sl f g u) {base : Nat}
    (placedU : ModuleFunctionAt (replaceFunction p sl u) u base) :
    (u, base) ∈ moduleLayout (replaceFunction p sl u) g.mod_atom.val := by
  have h := placedU
  unfold ModuleFunctionAt at h
  rw [s.twinFns.mod] at h
  exact h

/-- A point of a block of `g` at a placement of `u` lies in the placement. -/
theorem in_block (s : Setup p sl f g u) {base : Nat}
    (placedU : ModuleFunctionAt (replaceFunction p sl u) u base) {b : Nat} {blk : ssa.SsaBlock}
    (hblk : g.blocks.val[b]? = some blk) {pc : Nat} (lo : blockPc g base b ≤ pc)
    (hi : pc ≤ blockPc g base b + blk.instrs.val.length) : In p sl u ⟨g.mod_atom.val, pc⟩ := by
  have b0 : blockPc g base 0 = base := by simp [blockPc]
  have m := BeamcProofs.Opt.Extracted.CoreToFullSsa.blockPc_mono (f := g) (base := base) (Nat.zero_le b)
  have e := BeamcProofs.Opt.Extracted.CoreToFullSsa.terminator_before_end (f := g) (base := base) hblk
  refine ⟨base, placed_u s placedU, by simp only; omega, ?_⟩
  simp only
  rw [s.sameLayout.blockPc, s.ulen]
  omega

section
variable {funIndex : Option BeamcProofs.Opt.Extracted.CoreToFullSsa.FunIndexTable} (s : Setup p sl f g u) {external : FullMachine.Exports} {TT : FullSsa.Program}
  (hT : programExt (replaceFunction p sl g) external funIndex = some TT) (ff : FFacts f)
  {World : Type} {runtime : Runtime World}

/-- **A chain's temporaries are fresh slots.** -/
theorem freshF {c : ChainSite} (hc : ChainsExt.chainsOf s hT ff runtime c) : ∀ r, c.fresh r → F f g r := by
  obtain ⟨base, placed, placedU, eb, heb, b, hb, site, hs, rfl⟩ := hc
  intro r hr
  simp only [siteChain] at hr
  obtain ⟨v, rfl, hv⟩ := (Classical.choice (ChainsExt.site_chainOut s hT ff placed heb hb hs runtime)).freshSlots r hr
  refine ⟨eb, heb, v, rfl, ?_⟩
  have hg : b < g.blocks.val.length := by rw [s.glen]; exact hb
  have hu : b < u.blocks.val.length := by rw [s.ulen]; exact hg
  have sok := (s.tri hb hg hu).sites_ok site hs
  have := s.T_mono b (Nat.le_of_lt hb)
  have := sok.n0
  rw [s.T0] at *
  omega

/-- **A chain's points lie in the placement.** -/
theorem chainIn {c : ChainSite} (hc : ChainsExt.chainsOf s hT ff runtime c) :
    ∀ pc, c.a ≤ pc → pc ≤ c.a + c.rows.length → In p sl u ⟨c.m, pc⟩ := by
  obtain ⟨base, placed, placedU, eb, heb, b, hb, site, hs, rfl⟩ := hc
  intro pc lo hi
  have len := (Classical.choice (ChainsExt.site_chainOut s hT ff placed heb hb hs runtime)).length
  simp only [siteChain, Chains.deref_val] at lo hi len ⊢
  have hg : b < g.blocks.val.length := by rw [s.glen]; exact hb
  obtain ⟨fit, pos⟩ := site_fits s hb hs
  simp only [Site.len] at fit pos
  exact in_block s placedU (List.getElem?_eq_getElem hg) (by omega) (by omega)

/-- **A chain's failure target lies in the placement.** -/
theorem failIn {c : ChainSite} {tg : Nat} (hc : ChainsExt.chainsOf s hT ff runtime c)
    (hf : c.wide.failBlock = some tg) : In p sl u ⟨c.m, tg⟩ := by
  obtain ⟨base, placed, placedU, eb, heb, b, hb, site, hs, rfl⟩ := hc
  generalize hco : Classical.choice (ChainsExt.site_chainOut s hT ff placed heb hb hs runtime) = co at hf
  simp only [siteChain] at hf ⊢
  have hg : b < g.blocks.val.length := by rw [s.glen]; exact hb
  have hu : b < u.blocks.val.length := by rw [s.ulen]; exact hg
  have sok := (s.tri hb hg hu).sites_ok site hs
  obtain ⟨dsts, op, args, fail, hi, notBif, -⟩ := split_chunks_shape sok.ok
  have wt0 := co.wideTranslated
  have wt : instr g base eb.params.val (.Prim dsts op args fail) (programLink (replaceFunction p sl g) funIndex) =
      some (.prim co.wide) := by rw [← hi]; exact wt0
  have cont := Shared.instr_prim_fail notBif wt
  rw [hf] at cont
  obtain ⟨e1, e2⟩ := BeamcProofs.Sim.SsaToMach.StackMapCheck.Semantics.continuation_spec cont
  cases hfl : fail with
  | none => rw [hfl] at e1; cases e1
  | some tb =>
    rw [hfl] at e1
    simp only [Option.map_some, Option.some.injEq] at e1
    obtain ⟨tblk, htblk, -⟩ := e2 tb hfl
    subst e1
    exact in_block s placedU htblk (Nat.le_refl _) (by omega)

/-- **The wide row reads no fresh slot.** -/
theorem wideClean {c : ChainSite} (hc : ChainsExt.chainsOf s hT ff runtime c) :
    ∀ o ∈ c.wide.args, Scrub.CleanOp (In := In p sl u) (F := F f g) ⟨c.m, c.a⟩ o := by
  obtain ⟨base, placed, placedU, eb, heb, b, hb, site, hs, rfl⟩ := hc
  generalize hco : Classical.choice (ChainsExt.site_chainOut s hT ff placed heb hb hs runtime) = co
  simp only [siteChain]
  have hg : b < g.blocks.val.length := by rw [s.glen]; exact hb
  have hu : b < u.blocks.val.length := by rw [s.ulen]; exact hg
  have sok := (s.tri hb hg hu).sites_ok site hs
  have f0 := ff.prim (List.getElem?_eq_getElem hb) sok.orig sok.ok
  obtain ⟨dsts, op, args, fail, hi, notBif, -⟩ := split_chunks_shape sok.ok
  have wt0 := co.wideTranslated
  have wt : instr g base eb.params.val (.Prim dsts op args fail) (programLink (replaceFunction p sl g) funIndex) =
      some (.prim co.wide) := by rw [← hi]; exact wt0
  obtain ⟨fb, hfb⟩ := continuation_of_instr notBif wt
  have hp : ∃ q, prim op = some q := by
    cases hq : prim op with
    | some q => exact ⟨q, rfl⟩
    | none =>
      exfalso
      cases op
      case Bif a b c => exact notBif a b c rfl
      all_goals simp_all [instr]
  obtain ⟨q, hq⟩ := hp
  rw [Shared.instr_prim' notBif hq hfb] at wt
  simp only [Option.some.injEq, Block.prim.injEq] at wt
  rw [← wt]
  rintro o ho k hk ⟨-, hF⟩
  simp only [List.mem_map] at ho
  obtain ⟨v, hv, rfl⟩ := ho
  simp only [operand, Operand.param.injEq, Nat.add_right_cancel_iff] at hk
  have below : v.val < f.val_types.val.length := f0.below v (by rw [hi]; simp [instrOperands, hv])
  rw [← hk] at hF
  exact not_F heb below hF
end

end BeamcProofs.Sim.SsaToMach.LowerRtSplitWide.PointsExt
