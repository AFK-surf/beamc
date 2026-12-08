import BeamcProofs.Opt.Extracted.UnboxScalarInts

namespace BeamcProofs.Opt.Extracted.UnboxScalar

open Aeneas Aeneas.Std Result ControlFlow BeamcCore.Opt
open BeamcProofs.Ssa (add1_ok bind_eq_ok push_ok)
open Specret (Functions Values read_row open_row written_row)

theorem allocate_integer {before after : ssa.SsaFunction} {facts updated : opt.facts.Facts}
    {fi : Usize} {raw : ssa.ValId} {fact : witness.ValFact}
    (run : opt.rewrite.new_val before facts fi .I64 fact = ok (raw, after, updated)) :
    raw = UScalar.cast .U32 before.val_types.len ∧
    after.val_types.val = before.val_types.val ++ [.I64] ∧ after = { before with val_types := after.val_types } := by
  simp only [opt.rewrite.new_val, lift, bind_ok] at run
  obtain ⟨_, appended, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  cases Result.ok_injective run
  exact ⟨rfl, push_ok _ _ _ appended, rfl⟩

inductive ShadowSource (fi i : Usize) (kind : opt.unbox.Kind) (before : Functions) (facts : opt.facts.Facts) :
    ssa.ValId → Functions → opt.facts.Facts → Prop where
  | reuse {raw} : kind = .Box raw → ShadowSource fi i kind before facts raw before facts
  | allocate {raw after updated original grown fact} :
      (∀ x, kind ≠ .Box x) →
      before.val[fi.val]? = some original →
      opt.facts.Facts.val facts fi (UScalar.cast .U32 i) = ok fact →
      opt.rewrite.new_val original facts fi .I64 fact = ok (raw, grown, updated) →
      after.val = before.val.set fi.val grown →
      ShadowSource fi i kind before facts raw after updated

private theorem allocate_source {fi i : Usize} {kind : opt.unbox.Kind} {before : Functions}
    {facts updated : opt.facts.Facts} {after : Functions} {raw : ssa.ValId}
    (isNew : ∀ value, kind ≠ .Box value)
    (run : (do
      let id ← lift (UScalar.cast .U32 i)
      let fact ← opt.facts.Facts.val facts fi id
      let (original, put) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice ssa.SsaFunction) before fi
      let (id, grown, next) ← opt.rewrite.new_val original facts fi .I64 fact
      ok (put grown, next, id)) = ok (after, updated, raw)) :
    ShadowSource fi i kind before facts raw after updated := by
  simp only [lift, bind_ok] at run
  obtain ⟨fact, knownFact, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨⟨original, _⟩, read, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨⟨_, grown, _⟩, allocated, run⟩ := (bind_eq_ok _ _ _).mp run
  cases Result.ok_injective run
  obtain ⟨known, rfl⟩ := open_row read
  exact .allocate isNew known knownFact allocated (alloc.vec.Vec.set_val_eq _ _ _)

inductive ShadowEntry (fi : Usize) (kinds : Kinds) (cf : opt.util.BitSet) (i : Usize)
    (functions : Functions) (facts : opt.facts.Facts) (table : Values) :
    Functions → opt.facts.Facts → Values → Prop where
  | skip : opt.util.BitSet.contains cf i = ok false → ShadowEntry fi kinds cf i functions facts table functions facts table
  | use {kind raw after updated next} :
      opt.util.BitSet.contains cf i = ok true → kinds.val[i.val]? = some kind →
      ShadowSource fi i kind functions facts raw after updated →
      next.val = table.val.set i.val raw → next.val[i.val]? = some raw →
      ShadowEntry fi kinds cf i functions facts table after updated next

private theorem shadow_row {fi n i j : Usize} {kinds : Kinds} {cf : opt.util.BitSet} {before after : Functions}
    {facts updated : opt.facts.Facts} {table next : Values}
    (run : opt.unbox.unbox_ints_loop6.body fi n kinds cf before facts i table = ok (.cont (after, updated, j, next))) :
    j.val = i.val + 1 ∧ ShadowEntry fi kinds cf i before facts table after updated next := by
  simp only [opt.unbox.unbox_ints_loop6.body] at run
  split at run
  · obtain ⟨flag, member, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨⟨_, _, _⟩, edit, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, inc, run⟩ := (bind_eq_ok _ _ _).mp run
    cases Result.ok_injective run
    refine ⟨add1_ok _ _ inc, ?_⟩
    cases flag <;> simp only [Bool.false_eq_true, ↓reduceIte] at edit
    · cases Result.ok_injective edit
      exact .skip member
    · obtain ⟨kind, selected, edit⟩ := (bind_eq_ok _ _ _).mp edit
      obtain ⟨⟨_, _, raw⟩, sourced, edit⟩ := (bind_eq_ok _ _ _).mp edit
      obtain ⟨⟨_, _⟩, slot, edit⟩ := (bind_eq_ok _ _ _).mp edit
      cases Result.ok_injective edit
      refine .use member (read_row selected) ?_ ?_ (written_row slot)
      · cases kind
        all_goals try solve | exact allocate_source (by intro value same; cases same) sourced
        cases Result.ok_injective sourced
        exact .reuse rfl
      · obtain ⟨_, rfl⟩ := open_row slot
        exact alloc.vec.Vec.set_val_eq _ _ _
  · cases Result.ok_injective run

inductive Shadows (fi : Usize) (kinds : Kinds) (cf : opt.util.BitSet) (functions : Functions)
    (facts : opt.facts.Facts) (seed : Values) : Nat → Functions → opt.facts.Facts → Values → Prop where
  | initial : Shadows fi kinds cf functions facts seed 0 functions facts seed
  | advance {i before f g table updated shadow} :
      Shadows fi kinds cf functions facts seed i.val before f table →
      ShadowEntry fi kinds cf i before f table g updated shadow →
      Shadows fi kinds cf functions facts seed (i.val + 1) g updated shadow

theorem allocate_shadows {fi n : Usize} {kinds : Kinds} {cf : opt.util.BitSet}
    {before after : Functions} {facts updated : opt.facts.Facts} {seed table : Values}
    (run : opt.unbox.unbox_ints_loop6 before fi facts n kinds cf 0#usize seed = ok (after, updated, table)) :
    Shadows fi kinds cf before facts seed n.val after updated table := by
  unfold opt.unbox.unbox_ints_loop6 at run
  refine loop_partial _ (fun (rows, known, i, shadows) =>
    i.val ≤ n.val ∧ Shadows fi kinds cf before facts seed i.val rows known shadows)
    (fun (rows, known, shadows) => Shadows fi kinds cf before facts seed n.val rows known shadows)
    ?_ _ ⟨Nat.zero_le _, .initial⟩ _ run
  rintro ⟨rows, known, i, shadows⟩ ⟨within, prior⟩
  constructor
  · intro out stop
    simp only [opt.unbox.unbox_ints_loop6.body] at stop
    split at stop
    · simp [bind_eq_ok] at stop
    · rename_i outside
      cases Result.ok_injective stop
      exact le_antisymm within (Nat.le_of_not_gt outside) ▸ prior
  · rintro ⟨out, next, j, shadow⟩ step
    obtain ⟨inc, action⟩ := shadow_row step
    have inside : i.val < n.val := by
      by_contra! outside
      have stop : ¬ i < n := by simpa using outside
      simp [opt.unbox.unbox_ints_loop6.body, stop] at step
    exact ⟨by omega, inc.symm ▸ .advance prior action⟩

/-- Allocating shadows only extends the value-type and fact tables. The
original block arena of every function is still present at its old index. -/
theorem Shadows.keeps_blocks {fi : Usize} {kinds : Kinds} {cf : opt.util.BitSet}
    {before after : Functions} {facts updated : opt.facts.Facts} {seed table : Values} {n : Nat}
    (run : Shadows fi kinds cf before facts seed n after updated table) :
    ∀ i : Nat, (after.val[i]?).map ssa.SsaFunction.blocks = (before.val[i]?).map ssa.SsaFunction.blocks := by
  induction run with
  | initial => intro _; rfl
  | advance _ action prior =>
    intro j
    rw [← prior j]
    cases action with
    | skip => rfl
    | use _ _ source _ _ =>
      cases source with
      | reuse => rfl
      | allocate _ atOriginal _ allocation written =>
        rw [written]
        by_cases same : j = fi.val
        · subst j
          rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp atOriginal).1, atOriginal]
          have shape := congrArg ssa.SsaFunction.blocks (allocate_integer allocation).2.2
          exact congrArg some shape
        · rw [List.getElem?_set_ne (Ne.symm same)]

theorem IntRewrite.current_blocks {p q : ssa.SsaProgram} {fi : Usize} {facts updated : opt.facts.Facts} {count : U32}
    (edit : IntRewrite p q fi facts updated count) : edit.grown.blocks = edit.analysis.original.blocks := by
  have agreement := (allocate_shadows edit.shadows).keeps_blocks fi.val
  rw [edit.grownAt, edit.analysis.originalAt] at agreement
  exact Option.some.inj agreement

/-- Integer and float unboxing use the same production terminator sweep.
Every remapped block therefore has the same parameters and code as it
had before the edge rewrite. -/
theorem IntRewrite.terminators {p q : ssa.SsaProgram} {fi : Usize} {facts next : opt.facts.Facts}
    {count : U32} (edit : IntRewrite p q fi facts next count) :
    Unbox.Sweep (fun old fin => Nonempty (Unbox.TerminatorRewrite edit.masks edit.shadow old fin))
      edit.rewritten edit.grown.blocks.len.val edit.remapped.val :=
  Unbox.terminator_sweep edit.remap

end BeamcProofs.Opt.Extracted.UnboxScalar
