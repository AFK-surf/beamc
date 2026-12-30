import BeamcProofs.Opt.Extracted.UnboxScalarInts

namespace BeamcProofs.Opt.Extracted.UnboxScalar

open Aeneas Aeneas.Std Result ControlFlow BeamcCore.Opt
open BeamcProofs.Ssa (add1_ok bind_eq_ok cast_usize)
open Specret (Functions read_row)

abbrev IncomingEdges := alloc.vec.Vec (U32 × U32)

def Known (cf : opt.util.BitSet) (value : ssa.ValId) : Prop :=
  opt.util.BitSet.contains cf (UScalar.cast .Usize value) = ok true

def CheckedIncoming (f : ssa.SsaFunction) (cf : opt.util.BitSet) (position : U32) (edges : IncomingEdges) : Prop :=
  ∀ (i : Nat) pred arm, edges.val[i]? = some (pred, arm) →
    ∃ value, opt.rewrite.edge_arg f pred arm (UScalar.cast .Usize position) = ok (some value) ∧ Known cf value

private theorem checked_incoming {f : ssa.SsaFunction} {functions : Functions} {fi : Usize}
    {cf : opt.util.BitSet} {position : U32} {edges : IncomingEdges}
    (fetch : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ssa.SsaFunction) functions fi = ok f)
    (run : opt.unbox.unbox_ints_loop2_loop0_loop0 functions fi cf position edges true 0#usize = ok true) :
    CheckedIncoming f cf position edges := by
  let seen (n : Nat) := ∀ i pred arm, i < n → edges.val[i]? = some (pred, arm) →
    ∃ value, opt.rewrite.edge_arg f pred arm (UScalar.cast .Usize position) = ok (some value) ∧ Known cf value
  unfold opt.unbox.unbox_ints_loop2_loop0_loop0 at run
  refine loop_partial _ (fun (valid, i) => valid = true → seen i.val)
    (fun valid => valid = true → CheckedIncoming f cf position edges) ?_ _ (by simp [seen]) _ run rfl
  rintro ⟨valid, i⟩ prior
  constructor
  · intro out stop good j pred arm indexed
    simp only [opt.unbox.unbox_ints_loop2_loop0_loop0.body, lift, bind_ok] at stop
    split at stop
    · simp [bind_eq_ok] at stop
    · rename_i outside
      cases Result.ok_injective stop
      have below := (List.getElem?_eq_some_iff.mp indexed).1
      have upTo : edges.val.length ≤ i.val := by simpa using outside
      exact prior good j pred arm (by omega) indexed
  · rintro ⟨flag, j⟩ step good
    subst flag
    simp only [opt.unbox.unbox_ints_loop2_loop0_loop0.body, fetch, lift, bind_ok] at step
    split at step
    · obtain ⟨⟨pred, arm⟩, atEdge, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨arg, read, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, accepted, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, inc, step⟩ := (bind_eq_ok _ _ _).mp step
      cases Result.ok_injective step
      cases arg with
      | none => cases Result.ok_injective accepted
      | some value =>
        obtain ⟨flag, member, accepted⟩ := (bind_eq_ok _ _ _).mp accepted
        cases flag <;> simp only [Bool.false_eq_true, ↓reduceIte] at accepted
        · cases Result.ok_injective accepted
        · intro k pred' arm' before read'
          by_cases earlier : k < i.val
          · exact prior (Result.ok_injective accepted) k pred' arm' earlier read'
          · have same : k = i.val := by have := add1_ok _ _ inc; omega
            subst k
            cases Option.some.inj ((read_row atEdge).symm.trans read')
            exact ⟨value, read, member⟩
    · cases Result.ok_injective step

def Checked (f : ssa.SsaFunction) (defs : Definitions) (edges : Incoming)
    (kinds : Kinds) (live : opt.util.BitSet) (i : Usize) : Prop :=
  opt.util.BitSet.contains live i = ok true →
    match kinds.val[i.val]? with
    | some (.Arith _ l r) => Known live l ∧ Known live r
    | some (.Div l r) => Known live l ∧ Known live r
    | some (.Rem l r) => Known live l ∧ Known live r
    | some (.BitBin _ l r) => Known live l ∧ Known live r
    | some (.BitUn _ x) => Known live x
    | some .Param => ∀ block position group, defs.val[i.val]? = some (.Param block position) →
        edges.val[block.val]? = some group → CheckedIncoming f live position group
    | _ => True

private theorem no_clear {live after : opt.util.BitSet} {i : Usize} {keep changed : Bool}
    (run : (if keep then ok (live, changed) else do
      let cleared ← opt.util.BitSet.clear_bit live i
      ok (cleared, true)) = ok (after, false)) :
    keep = true ∧ after = live ∧ changed = false := by
  cases keep
  · simp only [Bool.false_eq_true, ↓reduceIte] at run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    exact False.elim (Bool.noConfusion (congrArg Prod.snd (Result.ok_injective run)))
  · simp only [↓reduceIte] at run
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
    exact ⟨rfl, rfl, rfl⟩

private theorem stable_step {functions : Functions} {fi nv i j : Usize} {f : ssa.SsaFunction}
    {defs : Definitions} {edges : Incoming} {kinds : Kinds}
    {live after : opt.util.BitSet} {changed : Bool}
    (fetch : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ssa.SsaFunction) functions fi = ok f)
    (run : opt.unbox.unbox_ints_loop2_loop0.body functions fi nv defs edges kinds live i changed =
      ok (cont (after, j, false))) :
    changed = false ∧ after = live ∧ j.val = i.val + 1 ∧ Checked f defs edges kinds live i := by
  unfold opt.unbox.unbox_ints_loop2_loop0.body at run
  split at run
  swap
  · cases Result.ok_injective run
  obtain ⟨present, read, run⟩ := (bind_eq_ok _ _ _).mp run
  have carry (check : Checked f defs edges kinds live i)
      (step : (do let next ← i + 1#usize; ok (cont (live, next, changed))) =
        (ok (cont (after, j, false)) : Result (ControlFlow
          (opt.util.BitSet × Usize × Bool) (opt.util.BitSet × Usize × Bool)))) :
      changed = false ∧ after = live ∧ j.val = i.val + 1 ∧ Checked f defs edges kinds live i := by
    obtain ⟨_, inc, step⟩ := (bind_eq_ok _ _ _).mp step
    have flag := congrArg (fun value : ControlFlow (opt.util.BitSet × Usize × Bool)
        (opt.util.BitSet × Usize × Bool) => match value with | .cont (_, _, b) => b | .done _ => false)
      (Result.ok_injective step)
    cases Result.ok_injective step
    exact ⟨flag, rfl, add1_ok _ _ inc, check⟩
  cases present
  · exact carry (fun contradiction => by rw [read] at contradiction; cases Result.ok_injective contradiction) run
  · simp only [↓reduceIte] at run
    obtain ⟨kind, candidate, run⟩ := (bind_eq_ok _ _ _).mp run
    have candidateAt := read_row candidate
    cases kind
    case No =>
      exact carry (by intro _; simp [candidateAt]) run
    case Box =>
      exact carry (by intro _; simp [candidateAt]) run
    case Const =>
      exact carry (by intro _; simp [candidateAt]) run
    case Fix =>
      exact carry (by intro _; simp [candidateAt]) run
    case Arith op left right =>
      simp only [lift, bind_ok] at run
      obtain ⟨leftKnown, leftRead, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨keep, rightRead, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨⟨_, _⟩, retained, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨_, inc, run⟩ := (bind_eq_ok _ _ _).mp run
      cases Result.ok_injective run
      obtain ⟨rfl, same, unchanged⟩ := no_clear retained
      refine ⟨unchanged, same, add1_ok _ _ inc, ?_⟩
      cases leftKnown
      · cases Result.ok_injective rightRead
      · intro _
        simp only [candidateAt]
        exact ⟨leftRead, rightRead⟩
    case Div left right =>
      simp only [lift, bind_ok] at run
      obtain ⟨leftKnown, leftRead, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨keep, rightRead, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨⟨_, _⟩, retained, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨_, inc, run⟩ := (bind_eq_ok _ _ _).mp run
      cases Result.ok_injective run
      obtain ⟨rfl, same, unchanged⟩ := no_clear retained
      refine ⟨unchanged, same, add1_ok _ _ inc, ?_⟩
      cases leftKnown
      · cases Result.ok_injective rightRead
      · intro _
        simp only [candidateAt]
        exact ⟨leftRead, rightRead⟩
    case Rem left right =>
      simp only [lift, bind_ok] at run
      obtain ⟨leftKnown, leftRead, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨keep, rightRead, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨⟨_, _⟩, retained, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨_, inc, run⟩ := (bind_eq_ok _ _ _).mp run
      cases Result.ok_injective run
      obtain ⟨rfl, same, unchanged⟩ := no_clear retained
      refine ⟨unchanged, same, add1_ok _ _ inc, ?_⟩
      cases leftKnown
      · cases Result.ok_injective rightRead
      · intro _
        simp only [candidateAt]
        exact ⟨leftRead, rightRead⟩
    case BitBin bop left right =>
      simp only [lift, bind_ok] at run
      obtain ⟨leftKnown, leftRead, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨keep, rightRead, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨⟨_, _⟩, retained, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨_, inc, run⟩ := (bind_eq_ok _ _ _).mp run
      cases Result.ok_injective run
      obtain ⟨rfl, same, unchanged⟩ := no_clear retained
      refine ⟨unchanged, same, add1_ok _ _ inc, ?_⟩
      cases leftKnown
      · cases Result.ok_injective rightRead
      · intro _
        simp only [candidateAt]
        exact ⟨leftRead, rightRead⟩
    case BitUn bop x =>
      simp only [lift, bind_ok] at run
      obtain ⟨keep, xRead, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨⟨_, _⟩, retained, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨_, inc, run⟩ := (bind_eq_ok _ _ _).mp run
      cases Result.ok_injective run
      obtain ⟨rfl, same, unchanged⟩ := no_clear retained
      refine ⟨unchanged, same, add1_ok _ _ inc, ?_⟩
      intro _
      simp only [candidateAt]
      exact xRead
    case Param =>
      obtain ⟨defSite, found, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨⟨block, position⟩, unpacked, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨_, castRead, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨group, edgesRead, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨keep, scanned, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨⟨_, _⟩, retained, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨_, inc, run⟩ := (bind_eq_ok _ _ _).mp run
      cases Result.ok_injective run
      obtain ⟨rfl, same, unchanged⟩ := no_clear retained
      refine ⟨unchanged, same, add1_ok _ _ inc, ?_⟩
      intro _
      simp only [candidateAt]
      intro b slot group' atParam fromBlock
      cases Option.some.inj ((read_row found).symm.trans atParam)
      cases Result.ok_injective unpacked
      have indexed := read_row edgesRead
      simp only [lift] at castRead
      cases Result.ok_injective castRead
      rw [cast_usize] at indexed
      cases Option.some.inj (indexed.symm.trans fromBlock)
      exact checked_incoming fetch scanned

def Closed (f : ssa.SsaFunction) (defs : Definitions) (edges : Incoming) (kinds : Kinds)
    (live : opt.util.BitSet) (nv : Usize) : Prop :=
  ∀ i : Usize, i < nv → Checked f defs edges kinds live i

private theorem stable_sweep {functions : Functions} {fi nv last : Usize} {f : ssa.SsaFunction}
    {defs : Definitions} {edges : Incoming} {kinds : Kinds} {live after : opt.util.BitSet}
    (fetch : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ssa.SsaFunction) functions fi = ok f)
    (run : opt.unbox.unbox_ints_loop2_loop0 functions fi nv defs edges kinds live 0#usize false =
      ok (after, last, false)) :
    Closed f defs edges kinds after nv := by
  let checked (idx : Usize) (set : opt.util.BitSet) :=
    ∀ i : Usize, i < idx → Checked f defs edges kinds set i
  unfold opt.unbox.unbox_ints_loop2_loop0 at run
  refine loop_partial _ (fun (set, idx, flag) => flag = false → checked idx set)
    (fun (set, _, flag) => flag = false → Closed f defs edges kinds set nv) ?_ _
    (by intro _ i below; simp at below) _ run rfl
  rintro ⟨set, idx, flag⟩ prior
  constructor
  · rintro ⟨_, _, _⟩ stopped stable
    simp only [opt.unbox.unbox_ints_loop2_loop0.body] at stopped
    by_cases inside : idx < nv
    · rw [ite_eq_left inside] at stopped
      obtain ⟨present, _, stopped⟩ := (bind_eq_ok _ _ _).mp stopped
      cases present
      · simp [bind_eq_ok] at stopped
      · simp only [↓reduceIte] at stopped
        obtain ⟨kind, _, stopped⟩ := (bind_eq_ok _ _ _).mp stopped
        cases kind <;> simp [bind_eq_ok] at stopped
    · rw [ite_eq_right inside] at stopped
      cases Result.ok_injective stopped
      intro i before
      exact prior stable i (lt_of_lt_of_le before (le_of_not_gt inside))
  · rintro ⟨next, j, flag'⟩ step stable
    subst flag'
    obtain ⟨previous, rfl, inc, current⟩ := stable_step fetch step
    intro i before
    by_cases earlier : i < idx
    · exact prior previous i earlier
    · have pair : ¬ i.val < idx.val ∧ i.val < j.val := ⟨earlier, before⟩
      have same : i = idx := UScalar.eq_of_val_eq (by omega)
      exact same ▸ current

/-- The last complete sweep made no deletions, so the current set is
closed under integer arithmetic dependencies and incoming phi arguments. -/
theorem IntAnalysis.closed {p : ssa.SsaProgram} {fi : Usize} {facts : opt.facts.Facts}
    (analysis : IntAnalysis p fi facts)
    (fetch : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ssa.SsaFunction) p.functions fi =
      ok analysis.original) :
    Closed analysis.original analysis.defs analysis.edges analysis.kinds analysis.live
      analysis.original.val_types.len := by
  have run := analysis.close
  unfold opt.unbox.unbox_ints_loop2 at run
  refine loop_partial _ (fun (set, _, changed) => changed = false →
      Closed analysis.original analysis.defs analysis.edges analysis.kinds set analysis.original.val_types.len)
    (fun set => Closed analysis.original analysis.defs analysis.edges analysis.kinds set analysis.original.val_types.len)
    ?_ _ (by intro impossible; cases impossible) _ run
  rintro ⟨set, _, changed⟩ prior
  constructor
  · intro out stopped
    unfold opt.unbox.unbox_ints_loop2.body at stopped
    cases changed <;> simp only [Bool.false_eq_true, ↓reduceIte] at stopped
    · cases Result.ok_injective stopped
      exact prior rfl
    · simp [bind_eq_ok] at stopped
  · rintro ⟨next, _, flag⟩ step stable
    subst flag
    unfold opt.unbox.unbox_ints_loop2.body at step
    cases changed <;> simp only [Bool.false_eq_true, ↓reduceIte] at step
    · cases Result.ok_injective step
    · obtain ⟨⟨_, _, _⟩, swept, step⟩ := (bind_eq_ok _ _ _).mp step
      cases Result.ok_injective step
      exact stable_sweep fetch swept

end BeamcProofs.Opt.Extracted.UnboxScalar
