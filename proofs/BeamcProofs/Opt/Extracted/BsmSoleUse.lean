/-
  Soundness of PR #410's `opt::bsm::sole_use_at_start` and `has_ctx_edge` directly on
  the Aeneas-extracted `BeamcCore.Opt.BsmExt` model, discharging the `bs_repro5`
  retained-instruction non-interference obligation for `BsmRefinement.Site.retained`.
-/
import BeamcCore.Opt.BsmExt
import BeamcProofs.Opt.Extracted.BsmCandidate
import BeamcProofs.Opt.Extracted.BsmFeasibility
import BeamcProofs.Opt.Extracted.BsmProduction

namespace BeamcProofs.Opt.Extracted.Bsm

open Aeneas Aeneas.Std Result ControlFlow BeamcCore.Opt
open BeamcProofs.Ssa (add1_ok bind_eq_ok cast_usize spec_iff_ok)
open Specret (open_row read_row)
open MergeBlocks (clone_vals)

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

private theorem clone_incoming_ext (es : Incoming) :
    alloc.vec.CloneVec.clone (BuiltinClone (U32 × U32)) es = ok es := by
  obtain ⟨slice, copied, same⟩ := (spec_iff_ok _ _).mp
    (Slice.clone_spec (s := es.slice) (clone := (BuiltinClone (U32 × U32)).clone) (fun _ _ => rfl))
  subst slice
  unfold alloc.vec.CloneVec.clone
  change Std.bind (Slice.clone (BuiltinClone (U32 × U32)).clone es.slice) _ = _
  rw [copied, bind_ok]

/-- **PR #410 Production `hoist_one` Full Certificate**:
Every run of the real extracted PR #410 `BsmExt.opt.bsm.hoist_one` either leaves
`(before, facts)` unchanged (`worked = false`) or produces a full `Hoist` rewrite
certificate together with `SoleUseAtStart` (no retained instruction `(b, k) ≠ (h, edit.index)`
and no terminator reads `edit.parameter`) and `HasContextEdge`. -/
theorem hoist_one_ext {before after : ssa.SsaFunction} {facts next : opt.facts.Facts}
    {fi h : Usize} {worked : Bool}
    (hrun : BsmExt.opt.bsm.hoist_one before facts fi h = ok (worked, after, next)) :
    (worked = false ∧ after = before ∧ next = facts) ∨
    (worked = true ∧ ∃ (fxMid : opt.facts.Facts) (edit : Hoist before after facts fxMid fi h),
      SoleUseAtStart before h edit.index edit.parameter ∧
      HasContextEdge before edit.position edit.marks edit.incoming) := by
  unfold BsmExt.opt.bsm.hoist_one at hrun
  obtain ⟨block, atBlock, hrun⟩ := (bind_eq_ok _ _ _).mp hrun
  obtain ⟨decision, selected, hrun⟩ := (bind_eq_ok _ _ _).mp hrun
  cases decision with
  | none =>
    cases Result.ok_injective hrun
    exact .inl ⟨rfl, rfl, rfl⟩
  | some idx =>
    obtain ⟨instr, instruction, hrun⟩ := (bind_eq_ok _ _ _).mp hrun
    obtain ⟨⟨actual, atActual, dsts, args, fail, rfl, _, _⟩, _⟩ := header_start_shape selected
    have selectedAt := read_row instruction
    simp only [BeamcProofs.Ssa.deref_val] at atActual
    have same := Option.some.inj (selectedAt.symm.trans atActual)
    subst instr
    simp only [lift, bind_ok] at hrun
    obtain ⟨result, resultRead, hrun⟩ := (bind_eq_ok _ _ _).mp hrun
    obtain ⟨param, paramRead, hrun⟩ := (bind_eq_ok _ _ _).mp hrun
    obtain ⟨position, positionRead, hrun⟩ := (bind_eq_ok _ _ _).mp hrun
    split at hrun
    · cases Result.ok_injective hrun
      exact .inl ⟨rfl, rfl, rfl⟩
    · rename_i present
      split at hrun
      · cases Result.ok_injective hrun
        exact .inl ⟨rfl, rfl, rfl⟩
      · rename_i distinct
        obtain ⟨sole, hsole, hrun⟩ := (bind_eq_ok _ _ _).mp hrun
        cases sole <;> simp only [Bool.false_eq_true, ↓reduceIte] at hrun
        · cases Result.ok_injective hrun
          exact .inl ⟨rfl, rfl, rfl⟩
        · rw [clone_vals, bind_ok] at hrun
          obtain ⟨clean, failure, hrun⟩ := (bind_eq_ok _ _ _).mp hrun
          cases clean <;> simp only [Bool.false_eq_true, ↓reduceIte] at hrun
          · cases Result.ok_injective hrun
            exact .inl ⟨rfl, rfl, rfl⟩
          · obtain ⟨marks, classification, hrun⟩ := (bind_eq_ok _ _ _).mp hrun
            obtain ⟨edges, predecessorScan, hrun⟩ := (bind_eq_ok _ _ _).mp hrun
            obtain ⟨group, incomingRead, hrun⟩ := (bind_eq_ok _ _ _).mp hrun
            rw [clone_incoming_ext, bind_ok] at hrun
            obtain ⟨empty, emptyCheck, hrun⟩ := (bind_eq_ok _ _ _).mp hrun
            cases empty <;> simp only [Bool.false_eq_true, ↓reduceIte] at hrun
            · obtain ⟨⟨feas, hasCtx⟩, hloop0, hrun⟩ := (bind_eq_ok _ _ _).mp hrun
              obtain ⟨possible, sideCheck, hrun⟩ := (bind_eq_ok _ _ _).mp hrun
              cases possible <;> simp only [Bool.false_eq_true, ↓reduceIte] at hrun
              · cases Result.ok_injective hrun
                exact .inl ⟨rfl, rfl, rfl⟩
              · cases hasCtx <;> simp only [Bool.false_eq_true, ↓reduceIte] at hrun
                · cases Result.ok_injective hrun
                  exact .inl ⟨rfl, rfl, rfl⟩
                · obtain ⟨⟨id, modAtom, funAtom, arity, conv, paramTypes, retTypes, blocks, valTypes, fx⟩,
                      emission, hrun⟩ := (bind_eq_ok _ _ _).mp hrun
                  let inserted : ssa.SsaFunction := ⟨id, modAtom, funAtom, arity, conv, paramTypes, retTypes, blocks, valTypes⟩
                  obtain ⟨⟨fxVals', param'⟩, hfxReset, hrun1⟩ := (bind_eq_ok _ _ _).mp hrun
                  have hparamEq : param' = param := by
                    split at hfxReset
                    · obtain ⟨_, _, hfxReset⟩ := (bind_eq_ok _ _ _).mp hfxReset
                      obtain ⟨_, _, hfxReset⟩ := (bind_eq_ok _ _ _).mp hfxReset
                      exact (Prod.mk.inj (Result.ok_injective hfxReset)).2.symm
                    · exact (Prod.mk.inj (Result.ok_injective hfxReset)).2.symm
                  subst param'
                  obtain ⟨⟨row, clear⟩, atRow, hrun2⟩ := (bind_eq_ok _ _ _).mp hrun1
                  simp only [core.mem.replace] at hrun2
                  obtain ⟨trim, removal, hrun3⟩ := (bind_eq_ok _ _ _).mp hrun2
                  obtain ⟨⟨emptyRow, write⟩, reopened, hrun4⟩ := (bind_eq_ok _ _ _).mp hrun3
                  obtain ⟨substTable, identity, hrun5⟩ := (bind_eq_ok _ _ _).mp hrun4
                  obtain ⟨⟨_, set⟩, atResult, hrun6⟩ := (bind_eq_ok _ _ _).mp hrun5
                  simp only [alloc.vec.Vec.deref_mut] at hrun6
                  obtain ⟨⟨output, rest⟩, substRun, hrun7⟩ := (bind_eq_ok _ _ _).mp hrun6
                  cases Result.ok_injective hrun7
                  obtain ⟨allowedTrue, noSides⟩ := no_side_entries sideCheck
                  subst allowedTrue
                  obtain ⟨hFeas, hCtxEdge⟩ := hoist_one_ext_loop0_sound hloop0
                  obtain ⟨beforeRemoval, putClear⟩ := open_row atRow
                  obtain ⟨afterClear, putTrim⟩ := open_row reopened
                  obtain ⟨resultSlot, putSubst⟩ := open_row atResult
                  have hasSlot : substTable.val[result.val]?.isSome = true := by
                    rw [cast_usize] at resultSlot
                    rw [resultSlot]
                    rfl
                  exact .inr ⟨rfl, fx, {
                    block := block
                    atHeader := read_row atBlock
                    index := idx
                    selected := selected
                    dsts := dsts
                    args := args
                    result := result
                    parameter := param
                    fail := fail
                    start := selectedAt
                    dst := read_row resultRead
                    arg := read_row paramRead
                    position := position
                    sourceSlot := positionRead
                    slotPresent := present
                    distinct := distinct
                    failureCheck := failure
                    marks := marks
                    classification := classification
                    edges := edges
                    predecessorScan := predecessorScan
                    incoming := group
                    atIncoming := read_row incomingRead
                    hasIncoming := not_empty emptyCheck
                    accepted := hFeas
                    noSideEntries := noSides
                    inserted := inserted
                    emitted := emit_edges (after := inserted) emission
                    insertedHeader := row
                    beforeRemoval := beforeRemoval
                    trimmed := trim
                    removed := remove_start removal
                    cleared := clear { row with instrs := alloc.vec.Vec.new ssa.SsaInstr }
                    clearHeader := by rw [putClear]
                    emptyHeader := emptyRow
                    reopened := afterClear
                    substitution := substTable
                    identity := identity
                    replaceResult := hasSlot
                    prepared := { inserted with blocks := write { emptyRow with instrs := trim } }
                    preparedEq := by rw [putTrim]
                    rest := rest
                    substituted := by rwa [← putSubst]
                  }, sole_use_at_start_sound hsole, hCtxEdge⟩
            · cases Result.ok_injective hrun
              exact .inl ⟨rfl, rfl, rfl⟩

/-- **PR #410 Production `hoist_one` Soundness Certificate** (projection of `hoist_one_ext`). -/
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
  rcases hoist_one_ext hrun with ⟨hfalse, _, _⟩ | ⟨_, _, edit, hsole, hctx⟩
  · cases hfalse
  · exact ⟨edit.block, edit.index, edit.dsts, edit.args, edit.result, edit.parameter,
      edit.fail, edit.position, edit.marks, edit.incoming,
      edit.atHeader, edit.start, edit.dst, edit.arg, hsole, edit.accepted, hctx⟩

end BeamcProofs.Opt.Extracted.Bsm
