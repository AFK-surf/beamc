/-
  Soundness of PR #410's `opt::bsm::sole_use_at_start` and `has_ctx_edge` directly on
  the Aeneas-extracted `BeamcCore.Opt.BsmExt` model, discharging the `bs_repro5`
  retained-instruction non-interference obligation for `BsmRefinement.Site.retained`.
-/
import BeamcCore.Opt.BsmExt
import BeamcProofs.Opt.Extracted.BsmCandidate
import BeamcProofs.Opt.Extracted.BsmFeasibility

namespace BeamcProofs.Opt.Extracted.Bsm

open Aeneas Aeneas.Std Result ControlFlow BeamcCore.Opt
open BeamcProofs.Ssa (add1_ok bind_eq_ok cast_usize spec_iff_ok)
open Specret (read_row)

/-- Semantic meaning of `sole_use_at_start f h si c = ok true`:
no terminator in `f` and no instruction `(b, k) ≠ (h, si)` in `f` reads `c`. -/
def SoleUseAtStart (f : ssa.SsaFunction) (h si : Usize) (c : ssa.ValId) : Prop :=
  ∀ (b : Nat) (blk : ssa.SsaBlock), f.blocks.val[b]? = some blk →
    (∀ us, opt.ir.term_uses blk.term (alloc.vec.Vec.new ssa.ValId) = ok us → c ∉ us.val) ∧
    (∀ (k : Nat) (ins : ssa.SsaInstr), blk.instrs.val[k]? = some ins →
      ¬ (b = h.val ∧ k = si.val) →
      ∀ us, opt.ir.instr_uses ins (alloc.vec.Vec.new ssa.ValId) = ok us → c ∉ us.val)

theorem contains_val_false {vals : Slice ssa.ValId} {target : ssa.ValId}
    (hrun : BsmExt.opt.bsm.contains_val vals target = ok false) :
    target ∉ vals.val := by
  unfold BsmExt.opt.bsm.contains_val BsmExt.opt.bsm.contains_val_loop at hrun
  have hloop : ∀ (i : Nat), i < vals.val.length → vals.val[i]? ≠ some target := by
    refine loop_partial _
      (fun (st : Bool × Std.Usize) =>
        st.1 = false → ∀ i, i < st.2.val → vals.val[i]? ≠ some target)
      (fun out => out = false → ∀ i, i < vals.val.length → vals.val[i]? ≠ some target)
      ?_ _ (fun _ _ h => absurd h (Nat.not_lt_zero _)) _ hrun rfl
    rintro ⟨found, idx⟩ hprev
    constructor
    · intro out hstop hout
      simp only [BsmExt.opt.bsm.contains_val_loop.body] at hstop
      split at hstop
      · simp [bind_eq_ok] at hstop
      · rename_i hge
        cases Result.ok_injective hstop
        have hlen : vals.val.length ≤ idx.val := by scalar_tac
        intro i hi
        exact hprev hout i (by dsimp only; omega)
    · rintro ⟨nextFound, nextIdx⟩ hstep hnextFalse
      dsimp only at hnextFalse ⊢
      simp only [BsmExt.opt.bsm.contains_val_loop.body] at hstep
      split at hstep
      · rename_i hlt
        have hidxLt : idx.val < vals.val.length := by scalar_tac
        obtain ⟨vi, hvi, hstep⟩ := (bind_eq_ok _ _ _).mp hstep
        obtain ⟨eqb, heqb, hstep⟩ := (bind_eq_ok _ _ _).mp hstep
        obtain ⟨f1, hf1, hstep⟩ := (bind_eq_ok _ _ _).mp hstep
        obtain ⟨i2, hi2, hstep⟩ := (bind_eq_ok _ _ _).mp hstep
        cases Result.ok_injective hstep
        have heqbVal : eqb = decide (vi = target) := by
          unfold ssa.ValId.Insts.CoreCmpPartialEqValId.eq at heqb
          cases Result.ok_injective heqb; rfl
        have hviEq : vals.val[idx.val]? = some vi := by
          obtain ⟨y, hy, hyv⟩ := (spec_iff_ok _ _).1 (Slice.index_usize_spec vals idx hidxLt)
          rw [hy] at hvi; cases Result.ok_injective hvi
          rw [List.getElem?_eq_getElem hidxLt, hyv]
        have hnotEq : vi ≠ target ∧ found = false := by
          cases eqb with
          | true =>
            simp only [↓reduceIte] at hf1
            exact absurd ((Result.ok_injective hf1).trans hnextFalse) (by decide)
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at hf1
            have hff := (Result.ok_injective hf1).trans hnextFalse
            have hne : vi ≠ target := by
              intro hEq; subst hEq; simp at heqbVal
            exact ⟨hne, hff⟩
        have hi2v : nextIdx.val = idx.val + 1 := add1_ok idx nextIdx hi2
        intro i hi
        by_cases hlt' : i < idx.val
        · exact hprev hnotEq.2 i hlt'
        · have heqI : i = idx.val := by omega
          subst heqI
          rw [hviEq]
          intro hsome
          exact hnotEq.1 (Option.some.inj hsome)
      · cases Result.ok_injective hstep
  intro hmem
  obtain ⟨i, hi, hget⟩ := List.getElem_of_mem hmem
  exact hloop i hi (by rw [List.getElem?_eq_getElem hi, hget])

theorem instr_uses_val_false {instr : ssa.SsaInstr} {target : ssa.ValId}
    (hrun : BsmExt.opt.bsm.instr_uses_val instr target = ok false) :
    ∀ us, opt.ir.instr_uses instr (alloc.vec.Vec.new ssa.ValId) = ok us → target ∉ us.val := by
  unfold BsmExt.opt.bsm.instr_uses_val at hrun
  obtain ⟨us0, hus0, hcont⟩ := (bind_eq_ok _ _ _).mp hrun
  intro us hus
  rw [hus0] at hus
  cases Result.ok_injective hus
  simpa [BeamcProofs.Ssa.deref_val] using contains_val_false hcont

theorem term_uses_val_false {term : ssa.SsaTerm} {target : ssa.ValId}
    (hrun : BsmExt.opt.bsm.term_uses_val term target = ok false) :
    ∀ us, opt.ir.term_uses term (alloc.vec.Vec.new ssa.ValId) = ok us → target ∉ us.val := by
  unfold BsmExt.opt.bsm.term_uses_val at hrun
  obtain ⟨us0, hus0, hcont⟩ := (bind_eq_ok _ _ _).mp hrun
  intro us hus
  rw [hus0] at hus
  cases Result.ok_injective hus
  simpa [BeamcProofs.Ssa.deref_val] using contains_val_false hcont

theorem block_has_other_use_false {blk : ssa.SsaBlock} {is_header : Bool}
    {si : Std.Usize} {c : ssa.ValId}
    (hrun : BsmExt.opt.bsm.block_has_other_use blk is_header si c = ok false) :
    (∀ us, opt.ir.term_uses blk.term (alloc.vec.Vec.new ssa.ValId) = ok us → c ∉ us.val) ∧
    (∀ (k : Nat) (ins : ssa.SsaInstr), blk.instrs.val[k]? = some ins →
      ¬ (is_header = true ∧ k = si.val) →
      ∀ us, opt.ir.instr_uses ins (alloc.vec.Vec.new ssa.ValId) = ok us → c ∉ us.val) := by
  unfold BsmExt.opt.bsm.block_has_other_use at hrun
  obtain ⟨termFound, hterm, hloop⟩ := (bind_eq_ok _ _ _).mp hrun
  unfold BsmExt.opt.bsm.block_has_other_use_loop at hloop
  have hres :
      termFound = false ∧
      ∀ (k : Nat) (ins : ssa.SsaInstr), blk.instrs.val[k]? = some ins →
        ¬ (is_header = true ∧ k = si.val) →
        ∀ us, opt.ir.instr_uses ins (alloc.vec.Vec.new ssa.ValId) = ok us → c ∉ us.val := by
    refine loop_partial _
      (fun (st : Bool × Std.Usize) =>
        st.1 = false → termFound = false ∧
          ∀ (k : Nat) (ins : ssa.SsaInstr), k < st.2.val → blk.instrs.val[k]? = some ins →
            ¬ (is_header = true ∧ k = si.val) →
            ∀ us, opt.ir.instr_uses ins (alloc.vec.Vec.new ssa.ValId) = ok us → c ∉ us.val)
      (fun out => out = false → termFound = false ∧
        ∀ (k : Nat) (ins : ssa.SsaInstr), blk.instrs.val[k]? = some ins →
          ¬ (is_header = true ∧ k = si.val) →
          ∀ us, opt.ir.instr_uses ins (alloc.vec.Vec.new ssa.ValId) = ok us → c ∉ us.val)
      ?_ _ (fun h => ⟨h, fun _ _ hlt => absurd hlt (Nat.not_lt_zero _)⟩) _ hloop rfl
    rintro ⟨found, k⟩ hprev
    constructor
    · intro out hstop hout
      simp only [BsmExt.opt.bsm.block_has_other_use_loop.body] at hstop
      split at hstop
      · simp [bind_eq_ok] at hstop
      · rename_i hge
        cases Result.ok_injective hstop
        have hlen : blk.instrs.val.length ≤ k.val := by scalar_tac
        obtain ⟨htf, hAll⟩ := hprev hout
        refine ⟨htf, fun j ins hj => hAll j ins ?_ hj⟩
        have := (List.getElem?_eq_some_iff.mp hj).1; dsimp only; omega
    · rintro ⟨nextFound, nextK⟩ hstep hnextFalse
      dsimp only at hnextFalse ⊢
      simp only [BsmExt.opt.bsm.block_has_other_use_loop.body] at hstep
      split at hstep
      · rename_i hlt
        obtain ⟨si1, hsi1, hstep⟩ := (bind_eq_ok _ _ _).mp hstep
        obtain ⟨used, hused, hstep⟩ := (bind_eq_ok _ _ _).mp hstep
        obtain ⟨f1, hf1, hstep⟩ := (bind_eq_ok _ _ _).mp hstep
        obtain ⟨k1, hk1, hstep⟩ := (bind_eq_ok _ _ _).mp hstep
        cases Result.ok_injective hstep
        have hk1v : nextK.val = k.val + 1 := add1_ok k nextK hk1
        have hsi1At : blk.instrs.val[k.val]? = some si1 := read_row hsi1
        have hkeep : found = false ∧ (¬ (is_header = true ∧ k.val = si.val) → used = false) := by
          cases used with
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at hf1
            exact ⟨(Result.ok_injective hf1).trans hnextFalse, fun _ => rfl⟩
          | true =>
            simp only [↓reduceIte] at hf1
            cases is_header with
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte] at hf1
              exact absurd ((Result.ok_injective hf1).trans hnextFalse) (by decide)
            | true =>
              simp only [↓reduceIte] at hf1
              by_cases hks : k = si
              · simp only [hks, ↓reduceIte] at hf1
                refine ⟨(Result.ok_injective hf1).trans hnextFalse, fun hnot => ?_⟩
                exact absurd ⟨rfl, congrArg UScalar.val hks⟩ hnot
              · simp only [hks, ↓reduceIte] at hf1
                exact absurd ((Result.ok_injective hf1).trans hnextFalse) (by decide)
        obtain ⟨htf, hAll⟩ := hprev hkeep.1
        refine ⟨htf, fun j ins hjLt hjAt hnot us hus => ?_⟩
        by_cases hjPrev : j < k.val
        · exact hAll j ins hjPrev hjAt hnot us hus
        · have hjEq : j = k.val := by omega
          subst hjEq
          cases Option.some.inj (hsi1At.symm.trans hjAt)
          have husedFalse : used = false := hkeep.2 hnot
          subst husedFalse
          exact instr_uses_val_false hused us hus
      · cases Result.ok_injective hstep
  rw [hres.1] at hterm
  exact ⟨term_uses_val_false hterm, hres.2⟩

/-- **Extracted `opt::bsm::sole_use_at_start` Soundness.**
Directly on the real Aeneas-extracted `BsmExt.opt.bsm.sole_use_at_start`:
when it returns `ok true`, NO terminator and NO instruction `(b, k) ≠ (h, si)` anywhere
in `f` reads `c`. This formally prevents `bs_repro5`-style miscompilations where hoisting
`BsStartMatch(c)` onto incoming edges would expose the mutated match context to another
reader of the original binary `c`. -/
theorem sole_use_at_start_sound {f : ssa.SsaFunction} {h si : Std.Usize} {c : ssa.ValId}
    (hrun : BsmExt.opt.bsm.sole_use_at_start f h si c = ok true) :
    SoleUseAtStart f h si c := by
  unfold BsmExt.opt.bsm.sole_use_at_start BsmExt.opt.bsm.sole_use_at_start_loop at hrun
  refine loop_partial _
    (fun (st : Bool × Std.Usize) =>
      st.1 = true →
      ∀ (b : Nat) (blk : ssa.SsaBlock), b < st.2.val → f.blocks.val[b]? = some blk →
        (∀ us, opt.ir.term_uses blk.term (alloc.vec.Vec.new ssa.ValId) = ok us → c ∉ us.val) ∧
        (∀ (k : Nat) (ins : ssa.SsaInstr), blk.instrs.val[k]? = some ins →
          ¬ (b = h.val ∧ k = si.val) →
          ∀ us, opt.ir.instr_uses ins (alloc.vec.Vec.new ssa.ValId) = ok us → c ∉ us.val))
    (fun out => out = true → SoleUseAtStart f h si c)
    ?_ _ (fun _ _ _ hlt => absurd hlt (Nat.not_lt_zero _)) _ hrun rfl
  rintro ⟨ok1, b⟩ hprev
  constructor
  · intro out hstop hout
    simp only [BsmExt.opt.bsm.sole_use_at_start_loop.body] at hstop
    split at hstop
    · simp [bind_eq_ok] at hstop
    · rename_i hge
      cases Result.ok_injective hstop
      have hlen : f.blocks.val.length ≤ b.val := by scalar_tac
      intro j blk hj
      have hjLt := (List.getElem?_eq_some_iff.mp hj).1
      exact hprev hout j blk (by dsimp only; omega) hj
  · rintro ⟨nextOk, nextB⟩ hstep hnextTrue
    dsimp only at hnextTrue ⊢
    simp only [BsmExt.opt.bsm.sole_use_at_start_loop.body] at hstep
    split at hstep
    · rename_i hlt
      obtain ⟨sb, hsb, hstep⟩ := (bind_eq_ok _ _ _).mp hstep
      obtain ⟨other, hother, hstep⟩ := (bind_eq_ok _ _ _).mp hstep
      obtain ⟨ok2, hok2, hstep⟩ := (bind_eq_ok _ _ _).mp hstep
      obtain ⟨b1, hb1, hstep⟩ := (bind_eq_ok _ _ _).mp hstep
      cases Result.ok_injective hstep
      have hb1v : nextB.val = b.val + 1 := add1_ok b nextB hb1
      have hsbAt : f.blocks.val[b.val]? = some sb := read_row hsb
      have hkeep : other = false ∧ ok1 = true := by
        cases other with
        | true =>
          simp only [↓reduceIte] at hok2
          exact absurd ((Result.ok_injective hok2).trans hnextTrue) (by decide)
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at hok2
          exact ⟨rfl, (Result.ok_injective hok2).trans hnextTrue⟩
      obtain ⟨hotherFalse, hok1True⟩ := hkeep
      subst hotherFalse
      have hblkClean := block_has_other_use_false hother
      intro j blk hjLt hjAt
      by_cases hjPrev : j < b.val
      · exact hprev hok1True j blk hjPrev hjAt
      · have hjEq : j = b.val := by omega
        subst hjEq
        cases Option.some.inj (hsbAt.symm.trans hjAt)
        refine ⟨hblkClean.1, fun k ins hkAt hnot us hus => ?_⟩
        refine hblkClean.2 k ins hkAt (fun hpair => hnot ⟨?_, hpair.2⟩) us hus
        have := decide_eq_true_eq.mp hpair.1
        exact congrArg UScalar.val this
    · cases Result.ok_injective hstep

/-- PR #410's `hoist_one_loop0` checks BOTH `FeasibleIncoming` AND `has_ctx_edge`
(at least one incoming edge already carries a match context). -/
def HasContextEdge (f : ssa.SsaFunction) (p : Usize) (marks : Contexts) (es : Incoming) : Prop :=
  ∃ (i : Nat) (pred arm : U32) (v : ssa.ValId), es.val[i]? = some (pred, arm) ∧
    opt.rewrite.edge_arg f pred arm p = ok (some v) ∧ IsContext marks v

theorem hoist_one_ext_loop0_sound {f : ssa.SsaFunction} {header p : Usize}
    {marks : Contexts} {es : Incoming}
    (hrun : BsmExt.opt.bsm.hoist_one_loop0 f.id f.mod_atom f.fun_atom f.arity f.conv
      f.param_types f.ret_types f.blocks f.val_types header p marks es 0#usize true false =
      ok (true, true)) :
    FeasibleIncoming f header p marks es ∧ HasContextEdge f p marks es := by
  unfold BsmExt.opt.bsm.hoist_one_loop0 at hrun
  refine loop_partial _
    (fun (st : Std.Usize × Bool × Bool) =>
      (st.2.1 = true → ∀ i pred arm, i < st.1.val → es.val[i]? = some (pred, arm) →
        ∃ v, opt.rewrite.edge_arg f pred arm p = ok (some v) ∧
          (IsContext marks v ∨ PlainPredecessor f header pred)) ∧
      (st.2.2 = true → HasContextEdge f p marks es))
    (fun out => out = (true, true) → FeasibleIncoming f header p marks es ∧ HasContextEdge f p marks es)
    ?_ _ ⟨fun _ _ _ _ h => absurd h (Nat.not_lt_zero _), fun h => absurd h (by decide)⟩ _ hrun rfl
  rintro ⟨e, feas, hasCtx⟩ ⟨hfeas, hctx⟩
  constructor
  · rintro ⟨outF, outC⟩ hstop hEq
    cases hEq
    simp only [BsmExt.opt.bsm.hoist_one_loop0.body] at hstop
    split at hstop
    · simp [bind_eq_ok] at hstop
    · rename_i hge
      cases Result.ok_injective hstop
      have hlen : es.val.length ≤ e.val := by scalar_tac
      refine ⟨fun i pred arm hi => hfeas rfl i pred arm ?_ hi, hctx rfl⟩
      have := (List.getElem?_eq_some_iff.mp hi).1; dsimp only; omega
  · rintro ⟨nextE, nextF, nextC⟩ hstep
    simp only [BsmExt.opt.bsm.hoist_one_loop0.body, lift, bind_ok] at hstep
    split at hstep
    · rename_i hlt
      obtain ⟨⟨pred, arm⟩, hedge, hstep⟩ := (bind_eq_ok _ _ _).mp hstep
      obtain ⟨oarg, hoarg, hstep⟩ := (bind_eq_ok _ _ _).mp hstep
      obtain ⟨⟨f1, c1⟩, hbranch, hstep⟩ := (bind_eq_ok _ _ _).mp hstep
      obtain ⟨e1, he1, hstep⟩ := (bind_eq_ok _ _ _).mp hstep
      cases Result.ok_injective hstep
      have he1v : nextE.val = e.val + 1 := add1_ok e nextE he1
      have hedgeAt : es.val[e.val]? = some (pred, arm) := read_row hedge
      cases oarg with
      | none =>
        cases Result.ok_injective hbranch
        exact ⟨fun h => by dsimp only at h; exact absurd h (by decide), hctx⟩
      | some a =>
        obtain ⟨marked, hmark, hbranch⟩ := (bind_eq_ok _ _ _).mp hbranch
        have hmarkAt : marks.val[a.val]? = some marked := by
          have := read_row hmark; rwa [cast_usize] at this
        cases marked with
        | true =>
          simp only [↓reduceIte] at hbranch
          cases Result.ok_injective hbranch
          refine ⟨fun hf i pred' arm' hiLt hiAt => ?_, fun _ => ⟨e.val, pred, arm, a, hedgeAt, hoarg, hmarkAt⟩⟩
          dsimp only at hf hiLt
          by_cases hiPrev : i < e.val
          · exact hfeas hf i pred' arm' hiPrev hiAt
          · have hiEq : i = e.val := by omega
            subst hiEq
            cases Option.some.inj (hedgeAt.symm.trans hiAt)
            exact ⟨a, hoarg, Or.inl hmarkAt⟩
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at hbranch
          obtain ⟨sb, hsb, hbranch⟩ := (bind_eq_ok _ _ _).mp hbranch
          obtain ⟨jump, hjump, hbranch⟩ := (bind_eq_ok _ _ _).mp hbranch
          obtain ⟨b1, hb1, hbranch⟩ := (bind_eq_ok _ _ _).mp hbranch
          cases Result.ok_injective hbranch
          refine ⟨fun hf i pred' arm' hiLt hiAt => ?_, hctx⟩
          dsimp only at hf hiLt
          have hsbAt : f.blocks.val[pred.val]? = some sb := by
            have := read_row hsb; rwa [cast_usize] at this
          have hjumpTrue : jump = true ∧ pred.val ≠ header.val ∧ feas = true := by
            cases jump with
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte] at hb1
              exact absurd ((Result.ok_injective hb1).trans hf) (by decide)
            | true =>
              simp only [↓reduceIte] at hb1
              split at hb1
              · exact absurd ((Result.ok_injective hb1).trans hf) (by decide)
              · rename_i hne
                refine ⟨rfl, fun hsame => hne (UScalar.eq_of_val_eq (by rwa [cast_usize])),
                  (Result.ok_injective hb1).trans hf⟩
          by_cases hiPrev : i < e.val
          · exact hfeas hjumpTrue.2.2 i pred' arm' hiPrev hiAt
          · have hiEq : i = e.val := by omega
            subst hiEq
            cases Option.some.inj (hedgeAt.symm.trans hiAt)
            refine ⟨a, hoarg, Or.inr ⟨hjumpTrue.2.1, ?_⟩⟩
            cases hterm : sb.term <;> rw [hterm] at hjump <;> dsimp only at hjump
            all_goals try exact absurd ((Result.ok_injective hjump).trans hjumpTrue.1) (by decide)
            rename_i tgt args
            exact ⟨sb, tgt, args, hsbAt, hterm⟩
    · cases Result.ok_injective hstep

/-- **PR #410 Production `hoist_one` Soundness Certificate**:
Whenever the real extracted PR #410 `BsmExt.opt.bsm.hoist_one` performs a rewrite
(`worked = true`), it is guaranteed to have passed `sole_use_at_start` (`SoleUseAtStart`),
`fail_region_clean`, `FeasibleIncoming`, AND `HasContextEdge`.
In particular, NO retained instruction `(b, k) ≠ (h, si)` and NO terminator in `before`
reads the hoisted header parameter `c` — discharging the `bs_repro5` retained-site
obligation directly from the extracted Rust pass! -/
theorem hoist_one_ext_sole_use {before after : ssa.SsaFunction} {facts next : opt.facts.Facts}
    {fi h : Usize}
    (hrun : BsmExt.opt.bsm.hoist_one before facts fi h = ok (true, after, next)) :
    ∃ (blk : ssa.SsaBlock) (idx : Usize) (dsts args : Specret.Values) (m c : ssa.ValId)
      (fail : ssa.BlockId) (pidx : Usize) (marks : Contexts) (es : Incoming),
      before.blocks.val[h.val]? = some blk ∧
      blk.instrs.val[idx.val]? = some (.Prim dsts .BsStartMatch args (some fail)) ∧
      dsts.val[0]? = some m ∧
      args.val[0]? = some c ∧
      SoleUseAtStart before h idx c ∧
      FeasibleIncoming before h pidx marks es ∧
      HasContextEdge before pidx marks es := by
  unfold BsmExt.opt.bsm.hoist_one at hrun
  obtain ⟨blk, hblk, hrun⟩ := (bind_eq_ok _ _ _).mp hrun
  obtain ⟨dec, hsel, hrun⟩ := (bind_eq_ok _ _ _).mp hrun
  cases dec with
  | none => cases Result.ok_injective hrun
  | some idx =>
    obtain ⟨ins, hins, hrun⟩ := (bind_eq_ok _ _ _).mp hrun
    obtain ⟨⟨actual, hact, dsts, args, fail, rfl, _, _⟩, _⟩ := header_start_shape hsel
    have hinsAt := read_row hins
    simp only [BeamcProofs.Ssa.deref_val] at hact
    cases Option.some.inj (hinsAt.symm.trans hact)
    simp only [lift, bind_ok] at hrun
    obtain ⟨m, hm, hrun⟩ := (bind_eq_ok _ _ _).mp hrun
    obtain ⟨c, hc, hrun⟩ := (bind_eq_ok _ _ _).mp hrun
    obtain ⟨pidx, hpidx, hrun⟩ := (bind_eq_ok _ _ _).mp hrun
    split at hrun
    · cases Result.ok_injective hrun
    · split at hrun
      · cases Result.ok_injective hrun
      · obtain ⟨sole, hsole, hrun⟩ := (bind_eq_ok _ _ _).mp hrun
        cases sole with
        | false => cases Result.ok_injective hrun
        | true =>
          simp only [↓reduceIte] at hrun
          obtain ⟨_, _, hrun⟩ := (bind_eq_ok _ _ _).mp hrun
          obtain ⟨clean, _, hrun⟩ := (bind_eq_ok _ _ _).mp hrun
          cases clean with
          | false => cases Result.ok_injective hrun
          | true =>
            simp only [↓reduceIte] at hrun
            obtain ⟨marks, _, hrun⟩ := (bind_eq_ok _ _ _).mp hrun
            obtain ⟨edges, _, hrun⟩ := (bind_eq_ok _ _ _).mp hrun
            obtain ⟨v, _, hrun⟩ := (bind_eq_ok _ _ _).mp hrun
            obtain ⟨es, _, hrun⟩ := (bind_eq_ok _ _ _).mp hrun
            obtain ⟨emp, _, hrun⟩ := (bind_eq_ok _ _ _).mp hrun
            cases emp with
            | true => cases Result.ok_injective hrun
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte] at hrun
              obtain ⟨⟨feas, hasCtx⟩, hloop0, hrun⟩ := (bind_eq_ok _ _ _).mp hrun
              obtain ⟨feas1, hloop1, hrun⟩ := (bind_eq_ok _ _ _).mp hrun
              cases feas1 with
              | false => cases Result.ok_injective hrun
              | true =>
                simp only [↓reduceIte] at hrun
                cases hasCtx with
                | false => cases Result.ok_injective hrun
                | true =>
                  have hfeasTrue : feas = true := (no_side_entries hloop1).1
                  subst hfeasTrue
                  obtain ⟨hFeas, hCtxEdge⟩ := hoist_one_ext_loop0_sound hloop0
                  exact ⟨blk, idx, dsts, args, m, c, fail, pidx, marks, es,
                    read_row hblk, hinsAt, read_row hm, read_row hc,
                    sole_use_at_start_sound hsole, hFeas, hCtxEdge⟩

end BeamcProofs.Opt.Extracted.Bsm
