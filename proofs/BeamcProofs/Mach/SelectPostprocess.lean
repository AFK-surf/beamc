import BeamcProofs.Mach.SelectFinal

namespace BeamcProofs.Mach.SelectRefinement

open Aeneas Aeneas.Std Result ControlFlow
open BeamcCore.Mach BeamcCore.Opt beamc_core
open BeamcProofs.Opt.Escape (loop_success)
open BeamcProofs.Ssa (bind_eq_ok push_ok deref_val)
open BeamcProofs.Sim (LabelAt slice_index_ok')

private inductive BarrierAfter : mach.MachOp → Prop
  | jump (label : U32) : BarrierAfter (.Jmp label)
  | direct (callee : U32) : BarrierAfter (.TailJmpFunc callee)
  | indirect (reg : U8) : BarrierAfter (.TailJmpInd reg)
  | ret : BarrierAfter .Ret

private inductive RewriteRow (input : List mach.MachOp) (pc : Nat) :
    mach.MachOp → List mach.MachOp → Prop
  | keep (op : mach.MachOp) : RewriteRow input pc op [op]
  | barrier (op : mach.MachOp) (allowed : BarrierAfter op) :
      RewriteRow input pc op [op, .Trap]
  | elide (label : U32) (span : ∀ k, LabelAt input label k → LabelSpan input (pc + 1) k) :
      RewriteRow input pc (.Jmp label) []
  | deadLabel (label : U32) (unused : ∀ origin : Nat,
      input[origin]? ≠ some (mach.MachOp.Jmp label) ∧ ∀ cc, input[origin]? ≠ some (mach.MachOp.Jcc cc label)) :
      RewriteRow input pc (.Label label) []

private def rowPC (rows : List (List mach.MachOp)) (pc : Nat) : Nat :=
  (rows.take pc).flatten.length

private theorem rowNext {rows : List (List mach.MachOp)} {pc : Nat} {chunk : List mach.MachOp}
    (atRow : rows[pc]? = some chunk) : rowPC rows (pc + 1) = rowPC rows pc + chunk.length := by
  obtain ⟨inRange, same⟩ := List.getElem?_eq_some_iff.mp atRow
  unfold rowPC
  rw [List.take_succ_eq_append_getElem inRange, same, List.flatten_append]
  simp

private theorem atChunkHead {rows : List (List mach.MachOp)} {pc : Nat}
    {op : mach.MachOp} {rest : List mach.MachOp}
    (atRow : rows[pc]? = some (op :: rest)) :
    rows.flatten[rowPC rows pc]? = some op := by
  obtain ⟨inRange, same⟩ := List.getElem?_eq_some_iff.mp atRow
  have splitRows := (List.take_append_drop pc rows).symm
  rw [List.drop_eq_getElem_cons inRange, same] at splitRows
  have flat := congrArg List.flatten splitRows
  rw [List.flatten_append] at flat
  change rows.flatten = (rows.take pc).flatten ++ ((op :: rest) ++ (rows.drop (pc + 1)).flatten)
    at flat
  rw [flat]
  simp [rowPC]

private theorem layoutFromRows {input : List mach.MachOp} {rows : List (List mach.MachOp)}
    (size : rows.length = input.length)
    (rel : ∀ pc op chunk, input[pc]? = some op → rows[pc]? = some chunk →
      RewriteRow input pc op chunk) :
    FinalLayout input rows.flatten (rowPC rows) := by
  have chunkAt : ∀ pc op, input[pc]? = some op →
      ∃ chunk, rows[pc]? = some chunk ∧ RewriteRow input pc op chunk := by
    intro pc op read
    have inside : pc < rows.length := by
      rw [size]
      exact (List.getElem?_eq_some_iff.mp read).choose
    have found := List.getElem?_eq_getElem inside
    exact ⟨_, found, rel _ _ _ read found⟩
  have mapTarget {pc label} (atLabel : LabelAt input label pc)
      (used : ∃ origin : Nat, input[origin]? = some (mach.MachOp.Jmp label) ∨
        ∃ cc, input[origin]? = some (mach.MachOp.Jcc cc label)) :
      LabelAt rows.flatten label (rowPC rows pc) := by
    obtain ⟨chunk, found, row⟩ := chunkAt pc (.Label label) atLabel
    cases row with
    | keep => exact atChunkHead found
    | barrier _ allowed => cases allowed
    | deadLabel _ unused =>
      obtain ⟨origin, branch | ⟨cc, branch⟩⟩ := used
      · exact ((unused origin).1 branch).elim
      · exact ((unused origin).2 cc branch).elim
  have mapLabels {lo hi} (span : LabelSpan input lo hi) :
      LabelSpan rows.flatten (rowPC rows lo) (rowPC rows hi) := by
    apply span.map
    intro pc label atLabel
    obtain ⟨chunk, found, row⟩ := chunkAt pc (.Label label) atLabel
    cases row with
    | keep => rw [rowNext found]; exact .single (atChunkHead found)
    | barrier _ allowed => cases allowed
    | deadLabel =>
      rw [rowNext found, List.length_nil, Nat.add_zero]
      exact .refl _ _
  refine ⟨rfl, ?_, ?_, ?_⟩
  · intro pc op read
    obtain ⟨chunk, found, row⟩ := chunkAt pc op read
    cases row with
    | keep => exact .keep (atChunkHead found) (rowNext found)
    | barrier _ allowed =>
      have emitted := atChunkHead found
      cases allowed with
      | jump => exact .jump
      | direct => exact .tailDirect emitted
      | indirect => exact .tailIndirect emitted
      | ret => exact .stop emitted
    | elide => exact .jump
    | deadLabel =>
      exact .omitLabel (by simpa only [List.length_nil, Nat.add_zero] using rowNext found)
  · intro pc k label cc atOp atLabel
    exact mapTarget atLabel ⟨pc, .inr ⟨_, atOp⟩⟩
  · intro pc label read
    obtain ⟨chunk, found, row⟩ := chunkAt pc (.Jmp label) read
    cases row with
    | keep => exact .inl ⟨atChunkHead found, fun _ atLabel => mapTarget atLabel ⟨pc, .inl read⟩⟩
    | barrier => exact .inl ⟨atChunkHead found, fun _ atLabel => mapTarget atLabel ⟨pc, .inl read⟩⟩
    | elide _ span =>
      right
      intro k atLabel
      have covered := mapLabels (span k atLabel)
      simpa only [rowNext found, List.length_nil, Nat.add_zero] using covered

private theorem rewriteStream {ops : Slice mach.MachOp}
    {update : alloc.vec.Vec mach.MachOp → Usize → Result (alloc.vec.Vec mach.MachOp)}
    {initial out : alloc.vec.Vec mach.MachOp}
    (empty : initial.val = [])
    (one : ∀ {v next i op}, ops.val[i.val]? = some op → update v i = ok next →
      ∃ chunk, next.val = v.val ++ chunk ∧ RewriteRow ops.val i.val op chunk)
    (run : loop (fun (v, i) => do
      if i < ops.len then
        let next ← update v i
        let j ← i + 1#usize
        ok (cont (next, j))
      else ok (done v)) (initial, 0#usize) = ok out) :
    ∃ pcMap, FinalLayout ops.val out.val pcMap := by
  let body := fun (v, i) => do
    if i < ops.len then
      let next ← update v i
      let j ← i + 1#usize
      ok (cont (next, j))
    else ok (done v)
  let I := fun (st : alloc.vec.Vec mach.MachOp × Usize) =>
    ∃ rows : List (List mach.MachOp), rows.length = st.2.val ∧ st.2.val ≤ ops.val.length ∧
      st.1.val = rows.flatten ∧ ∀ pc op chunk, ops.val[pc]? = some op →
        rows[pc]? = some chunk → RewriteRow ops.val pc op chunk
  let Q := fun next : alloc.vec.Vec mach.MachOp => ∃ map, FinalLayout ops.val next.val map
  have start : I (initial, 0#usize) := ⟨[], rfl, Nat.zero_le _, empty, by simp⟩
  refine loop_success body I Q ?_ ?_ (initial, 0#usize) out start run
  · rintro ⟨v, i⟩ ⟨next, j⟩ ⟨rows, size, _, prev, rel⟩ step
    change rows.length = i.val at size
    simp only [body] at step
    split at step
    · rename_i within
      have bound : i.val < ops.val.length := by simpa using within
      obtain ⟨v', updateRun, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, advance, step⟩ := (bind_eq_ok _ _ _).mp step
      cases Result.ok_injective step
      have inc := mergeIndexNext advance
      have atOp := List.getElem?_eq_getElem bound
      obtain ⟨chunk, newRows, rule⟩ := one atOp updateRun
      refine ⟨rows ++ [chunk], by simp [size, inc], by change j.val ≤ _; omega,
        by rw [List.flatten_append, newRows, prev]; simp, ?_⟩
      intro pc op block read found
      by_cases within : pc < rows.length
      · rw [List.getElem?_append_left within] at found
        exact rel pc op block read found
      · rw [List.getElem?_append_right (Nat.le_of_not_gt within)] at found
        have eqIndex : pc = i.val := by
          have nonempty : pc - rows.length < 1 := (List.getElem?_eq_some_iff.mp found).choose
          omega
        subst pc
        rw [size, Nat.sub_self] at found
        have same : chunk = block := Option.some.inj found
        cases same
        cases Option.some.inj (atOp.symm.trans read)
        exact rule
    · cases Result.ok_injective step
  · rintro ⟨v, i⟩ next ⟨rows, size, upper, prev, rel⟩ step
    simp only [body] at step
    split at step
    · obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      cases Result.ok_injective step
    · rename_i outside
      cases Result.ok_injective step
      have all : ops.val.length ≤ i.val := Nat.le_of_not_gt (by simpa using outside)
      refine ⟨rowPC rows, ?_⟩
      rw [prev]
      exact layoutFromRows (size.trans (Nat.le_antisymm upper all)) rel

private theorem barrierAllowed {ops : Slice mach.MachOp} {i cold : Usize} {op : mach.MachOp}
    (read : ops.index_usize i = ok op) (run : mach.sls_barrier_needed ops i cold = ok true) :
    BarrierAfter op := by
  cases op with
  | Jmp label => exact .jump label
  | TailJmpFunc callee => exact .direct callee
  | TailJmpInd reg => exact .indirect reg
  | Ret => exact .ret
  | _ =>
    exfalso
    unfold mach.sls_barrier_needed at run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨trapped, _, run⟩ := (bind_eq_ok _ _ _).mp run
    cases trapped <;> simp [read, bind_ok] at run

private theorem barrierRow {ops : Slice mach.MachOp} {i cold : Usize}
    {v next : alloc.vec.Vec mach.MachOp} {op : mach.MachOp}
    (atOp : ops.val[i.val]? = some op) (run : mach.append_sls_op ops i cold v = ok next) :
    ∃ chunk, next.val = v.val ++ chunk ∧ RewriteRow ops.val i.val op chunk := by
  have read := slice_index_ok' ops i op atOp
  simp only [mach.append_sls_op, read, cloneOp, bind_ok] at run
  obtain ⟨one, push, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨needed, needs, run⟩ := (bind_eq_ok _ _ _).mp run
  cases needed with
  | false =>
    change ok one = ok next at run
    cases Result.ok_injective run
    exact ⟨[op], push_ok _ _ _ push, .keep op⟩
  | true =>
    exact ⟨[op, .Trap], by rw [push_ok _ _ _ run, push_ok _ _ _ push, List.append_assoc]; rfl,
      .barrier op (barrierAllowed read needs)⟩

/-- The target's barrier pass preserves execution with the original offsets
    shifted by whichever barriers it actually emitted. -/
theorem target_barriers_layout {target : Target} {ops out : alloc.vec.Vec mach.MachOp}
    (run : mach.target_barriers target ops = ok out) :
    ∃ pcMap, FinalLayout ops.val out.val pcMap := by
  unfold mach.target_barriers at run
  obtain ⟨x86, _, run⟩ := (bind_eq_ok _ _ _).mp run
  cases x86 with
  | false =>
    change ok ops = ok out at run
    cases Result.ok_injective run
    exact ⟨id, rfl, fun _ _ read => .keep read rfl, fun _ _ _ _ _ hit => hit,
      fun _ _ read => .inl ⟨read, fun _ hit => hit⟩⟩
  | true =>
    change mach.sls_barriers ops.deref = ok out at run
    unfold mach.sls_barriers at run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨cold, _, run⟩ := (bind_eq_ok _ _ _).mp run
    unfold mach.sls_barriers_from at run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    simpa only [deref_val] using rewriteStream rfl (fun read hit => barrierRow (cold := cold) read hit) run

private theorem label_follows_span {ops : Slice mach.MachOp} {start : Usize} {label : U32}
    (run : mach.peephole.label_follows ops start label = ok true) :
    ∃ k, LabelAt ops.val label k ∧ LabelSpan ops.val start.val k := by
  let body := mach.peephole.label_follows_loop.body ops label
  let I := fun index : Usize => LabelSpan ops.val start.val index.val
  let Q := fun yes : Bool => yes = true → ∃ k, LabelAt ops.val label k ∧
    LabelSpan ops.val start.val k
  refine loop_success body I Q ?_ ?_ start true (.refl _ _) run rfl
  · intro i next span step
    simp only [body, mach.peephole.label_follows_loop.body] at step
    split at step
    · rename_i inside
      have bound : i.val < ops.val.length := by simpa using inside
      obtain ⟨op, read, step⟩ := (bind_eq_ok _ _ _).mp step
      have atOp := List.getElem?_eq_getElem bound
      cases Result.ok_injective ((slice_index_ok' ops i _ atOp).symm.trans read)
      cases op : ops.val[i.val] <;> simp only [op, mach.peephole.label_of, bind_ok] at step
      all_goals try (cases Result.ok_injective step)
      split at step
      · cases Result.ok_injective step
      · obtain ⟨_, advance, step⟩ := (bind_eq_ok _ _ _).mp step
        cases Result.ok_injective step
        change LabelSpan _ _ next.val
        rw [mergeIndexNext advance]
        exact span.trans (.single (atOp.trans (congrArg some op)))
    · cases Result.ok_injective step
  · intro i yes span step isTrue
    subst yes
    simp only [body, mach.peephole.label_follows_loop.body] at step
    split at step
    · rename_i inside
      have bound : i.val < ops.val.length := by simpa using inside
      obtain ⟨op, read, step⟩ := (bind_eq_ok _ _ _).mp step
      have atOp := List.getElem?_eq_getElem bound
      cases Result.ok_injective ((slice_index_ok' ops i _ atOp).symm.trans read)
      cases op : ops.val[i.val] <;> simp only [op, mach.peephole.label_of, bind_ok] at step
      all_goals try (cases Result.ok_injective step)
      split at step
      · rename_i equal
        subst label
        exact ⟨i.val, atOp.trans (congrArg some op), span⟩
      · obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        cases Result.ok_injective step
    · cases Result.ok_injective step

/-- A successful elision walks the actual label sequence to its target.
    Uniqueness identifies that target with every source jump destination. -/
theorem elide_fallthrough_jmps_layout {ops : Slice mach.MachOp}
    {out : alloc.vec.Vec mach.MachOp}
    (unique : ∀ label i j, LabelAt ops.val label i → LabelAt ops.val label j → i = j)
    (run : mach.peephole.elide_fallthrough_jmps ops = ok out) :
    ∃ pcMap, FinalLayout ops.val out.val pcMap := by
  let update := fun (v : alloc.vec.Vec mach.MachOp) i => do
    let eliminate ← mach.peephole.is_fallthrough_jmp ops i
    if eliminate then ok v
    else
      let op ← ops.index_usize i
      let copied ← mach.MachOp.Insts.CoreCloneClone.clone op
      alloc.vec.Vec.push v copied
  have step {v next i op} (atOp : ops.val[i.val]? = some op) (run : update v i = ok next) :
      ∃ chunk, next.val = v.val ++ chunk ∧ RewriteRow ops.val i.val op chunk := by
    have read := slice_index_ok' ops i op atOp
    unfold update at run
    obtain ⟨eliminate, tested, run⟩ := (bind_eq_ok _ _ _).mp run
    cases eliminate with
    | false =>
      change (do
        let original ← ops.index_usize i
        let copied ← mach.MachOp.Insts.CoreCloneClone.clone original
        alloc.vec.Vec.push v copied) = _ at run
      have pushed : alloc.vec.Vec.push v op = ok next := by
        simpa only [read, cloneOp, bind_tc_eq, bind_ok] using run
      exact ⟨[op], push_ok _ _ _ pushed, .keep op⟩
    | true =>
      change ok v = ok next at run
      cases Result.ok_injective run
      have test := tested
      simp only [mach.peephole.is_fallthrough_jmp, read, bind_ok] at test
      cases op <;> try (cases Result.ok_injective test)
      rename_i label
      obtain ⟨start, advance, follows⟩ := (bind_eq_ok _ _ _).mp test
      obtain ⟨targetPC, atTarget, span⟩ := label_follows_span follows
      rw [mergeIndexNext advance] at span
      exact ⟨[], by simp, .elide label fun k hit => by
        rw [unique label k targetPC hit atTarget]
        exact span⟩
  apply rewriteStream (update := update)
    (initial := alloc.vec.Vec.with_capacity mach.MachOp ops.len) rfl step
  unfold mach.peephole.elide_fallthrough_jmps mach.peephole.elide_fallthrough_jmps_loop at run
  convert run using 2
  funext ⟨v, i⟩
  simp only [mach.peephole.elide_fallthrough_jmps_loop.body, update, Aeneas.Std.bind_assoc,
    bind_tc_eq]

private def cfgDirectTarget : mach.MachOp → Option U32
  | .Jmp label | .Jcc _ label => some label
  | _ => none

private theorem cfgReferenceStep {base next : Slice Bool} {op : mach.MachOp}
    (run : mach.peephole.record_branch_reference base op = ok next) :
    next.val.length = base.val.length ∧
    (∀ i : Nat, base.val[i]? = some true → next.val[i]? = some true) ∧
    (∀ label, cfgDirectTarget op = some label →
      (UScalar.cast .Usize label).val < next.val.length →
      next.val[(UScalar.cast .Usize label).val]? = some true) := by
  have keep (none : cfgDirectTarget op = Option.none) (eq : base = next) :
      next.val.length = base.val.length ∧
      (∀ i : Nat, base.val[i]? = some true → next.val[i]? = some true) ∧
      (∀ label, cfgDirectTarget op = some label →
        (UScalar.cast .Usize label).val < next.val.length →
        next.val[(UScalar.cast .Usize label).val]? = some true) := by
    subst next
    simp [none]
  have mark {label : U32} (target : cfgDirectTarget op = some label)
      (run : mach.peephole.mark_reference base label = ok next) :
      next.val.length = base.val.length ∧
      (∀ i : Nat, base.val[i]? = some true → next.val[i]? = some true) ∧
      (∀ l, cfgDirectTarget op = some l →
        (UScalar.cast .Usize l).val < next.val.length →
        next.val[(UScalar.cast .Usize l).val]? = some true) := by
    let k := UScalar.cast .Usize label
    simp only [mach.peephole.mark_reference, lift, bind_ok] at run
    split at run
    · obtain ⟨inside, marked⟩ := BeamcCore.Opt.InterfProofs.update_ok _ _ _ _ run
      refine ⟨by rw [marked, List.length_set], ?_, ?_⟩
      · intro i prior
        rw [marked]
        by_cases same : i = k.val
        · subst i
          exact List.getElem?_set_self inside
        · rwa [List.getElem?_set_ne (Ne.symm same)]
      · intro l got _
        have same : l = label := Option.some.inj (got.symm.trans target)
        subst l
        rw [marked]
        exact List.getElem?_set_self inside
    · rename_i outside
      cases Result.ok_injective run
      refine ⟨rfl, fun _ read => read, ?_⟩
      intro l got inside
      have same : l = label := Option.some.inj (got.symm.trans target)
      subst l
      exact (outside (by simpa using inside)).elim
  cases op <;> first | exact keep rfl (Result.ok_injective run) | exact mark rfl run

private theorem cfgBranchMarks {ops : Slice mach.MachOp} {initial final : alloc.vec.Vec Bool}
    (run : mach.peephole.simplify_cfg_loop1 ops initial 0#usize = ok final) :
    ∀ (pc : Nat) op label, ops.val[pc]? = some op → cfgDirectTarget op = some label →
      UScalar.cast .Usize label < final.deref.len →
      final.deref.index_usize (UScalar.cast .Usize label) = ok true := by
  let body := fun p : alloc.vec.Vec Bool × Usize => mach.peephole.simplify_cfg_loop1.body ops p.1 p.2
  let covered := fun (pc : Nat) (marks : Slice Bool) =>
    ∀ i op label, i < pc → ops.val[i]? = some op → cfgDirectTarget op = some label →
      (UScalar.cast .Usize label).val < marks.val.length →
      marks.val[(UScalar.cast .Usize label).val]? = some true
  have all : covered ops.val.length final.deref := by
    let I := fun p : alloc.vec.Vec Bool × Usize => covered p.2.val p.1.deref
    refine loop_success body I (fun marks => covered ops.val.length marks.deref) ?_ ?_ _ _
      (by intro pc op label before; exact (Nat.not_lt_zero _ before).elim) run
    · rintro ⟨before, i⟩ ⟨after, next⟩ prior step
      simp only [body, mach.peephole.simplify_cfg_loop1.body] at step
      split at step
      · rename_i inside
        have atOp := List.getElem?_eq_getElem (show i.val < ops.val.length by simpa using inside)
        simp only [lift, bind_ok, slice_index_ok' _ _ _ atOp] at step
        obtain ⟨marks, mark, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨j, inc, step⟩ := (bind_eq_ok _ _ _).mp step
        cases Result.ok_injective step
        obtain ⟨length, preserves, sets⟩ := cfgReferenceStep mark
        intro pc op label beforeNext read target bound
        change pc < next.val at beforeNext
        rw [mergeIndexNext inc] at beforeNext
        simp only [deref_val] at bound ⊢
        change (UScalar.cast .Usize label).val < marks.val.length at bound
        change marks.val[(UScalar.cast .Usize label).val]? = some true
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ beforeNext) with earlier | thisRow
        · have priorBound : (UScalar.cast .Usize label).val < before.deref.val.length := by
            rw [deref_val]
            change (UScalar.cast .Usize label).val < before.slice.val.length
            rwa [← length]
          apply preserves
          simpa only [deref_val, alloc.vec.Vec.val] using prior pc op label earlier read target priorBound
        · subst pc
          cases Option.some.inj (atOp.symm.trans read)
          exact sets _ target bound
      · cases Result.ok_injective step
    · rintro ⟨before, i⟩ out prior step
      simp only [body, mach.peephole.simplify_cfg_loop1.body] at step
      split at step
      · simp only [lift, bind_ok] at step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        cases Result.ok_injective step
      · rename_i outside
        cases Result.ok_injective step
        have done : ops.val.length ≤ i.val := Nat.le_of_not_gt (by simpa using outside)
        intro pc op label earlier
        exact prior pc op label (Nat.lt_of_lt_of_le earlier done)
  intro pc op label read target bound
  apply slice_index_ok'
  exact all pc op label (BeamcProofs.Sim.getSome_lt read) read target (by simpa using bound)

/-- Conditions for the one-row CFG rewrites represented by `FinalLayout`.
    They concern the input stream and the tables used by the extracted
    pass. Branch inversion, jump-to-exit folding, and skipping a dead
    region require a different simulation rule. -/
structure CfgLayoutInput (ops : Slice mach.MachOp) (referenced returns traps : Slice Bool) : Prop where
  unique : ∀ l i j, LabelAt ops.val l i → LabelAt ops.val l j → i = j
  exits : ∀ (pc : Nat) (l : U32), ops.val[pc]? = some (.Jmp l) →
    UScalar.cast .Usize l < referenced.len →
    returns.index_usize (UScalar.cast .Usize l) = ok false ∧
    traps.index_usize (UScalar.cast .Usize l) = ok false
  conditional : ∀ (pc : Nat) (cc : mach.Cond) (yes no : U32),
    ops.val[pc]? = some (.Jcc cc yes) → ops.val[pc + 1]? = some (.Jmp no) →
    mach.peephole.cond_invertible cc = ok true →
    ∀ after : Usize, after.val = pc + 2 → mach.peephole.label_follows ops after yes = ok false
  region : ∀ (i j : Usize) (op : mach.MachOp),
    ops.val[i.val]? = some op → i + 1#usize = ok j →
    mach.peephole.is_unconditional_transfer op = ok true →
    mach.peephole.dead_cfg_region_end ops j referenced = ok j

private def cfgCarry (ops : Slice mach.MachOp) (referenced : Slice Bool)
    (j : Usize) (op : mach.MachOp) (v : alloc.vec.Vec mach.MachOp) :
    Result ((Usize × Bool) × alloc.vec.Vec mach.MachOp) := do
  let transfer ← mach.peephole.is_unconditional_transfer op
  let copy ← mach.MachOp.Insts.CoreCloneClone.clone op
  let out ← v.push copy
  if transfer then
    let next ← mach.peephole.dead_cfg_region_end ops j referenced
    ok ((next, next != j), out)
  else ok ((j, false), out)

private theorem cfgCarryRow {ops : Slice mach.MachOp} {referenced returns traps : Slice Bool}
    (safe : CfgLayoutInput ops referenced returns traps)
    {i j next : Usize} {op : mach.MachOp} {v out : alloc.vec.Vec mach.MachOp} {changed : Bool}
    (read : ops.val[i.val]? = some op) (inc : i + 1#usize = ok j)
    (run : cfgCarry ops referenced j op v = ok ((next, changed), out)) :
    next = j ∧ out.val = v.val ++ [op] := by
  unfold cfgCarry at run
  obtain ⟨transfer, tested, run⟩ := (bind_eq_ok _ _ _).mp run
  rw [cloneOp, bind_ok] at run
  obtain ⟨written, push, run⟩ := (bind_eq_ok _ _ _).mp run
  cases transfer with
  | false =>
    change ok ((j, false), written) = ok ((next, changed), out) at run
    cases Result.ok_injective run
    exact ⟨rfl, push_ok _ _ _ push⟩
  | true =>
    simp only [ite_true, safe.region i j op read inc tested, bind_ok] at run
    cases Result.ok_injective run
    exact ⟨rfl, push_ok _ _ _ push⟩

private theorem rewriteCfgRow {ops : Slice mach.MachOp} {referenced returns traps : Slice Bool}
    (safe : CfgLayoutInput ops referenced returns traps)
    (markBranch : ∀ (pc : Nat) op label, ops.val[pc]? = some op → cfgDirectTarget op = some label →
      UScalar.cast .Usize label < referenced.len →
      referenced.index_usize (UScalar.cast .Usize label) = ok true)
    {i next : Usize} {op : mach.MachOp} {v out : alloc.vec.Vec mach.MachOp} {changed : Bool}
    (read : ops.val[i.val]? = some op)
    (run : mach.peephole.rewrite_cfg_op ops i referenced returns traps v =
      ok ((next, changed), out)) :
    next.val = i.val + 1 ∧
      ∃ chunk, out.val = v.val ++ chunk ∧ RewriteRow ops.val i.val op chunk := by
  unfold mach.peephole.rewrite_cfg_op at run
  obtain ⟨j, inc, run⟩ := (bind_eq_ok _ _ _).mp run
  rw [slice_index_ok' _ _ _ read, bind_ok] at run
  have keep {op : mach.MachOp} (read : ops.val[i.val]? = some op)
      (run : cfgCarry ops referenced j op v = ok ((next, changed), out)) :
      next.val = i.val + 1 ∧
        ∃ chunk, out.val = v.val ++ chunk ∧ RewriteRow ops.val i.val op chunk := by
    obtain ⟨rfl, rows⟩ := cfgCarryRow safe read inc run
    exact ⟨mergeIndexNext inc, [op], rows, .keep op⟩
  cases op
  all_goals try (exact keep read run)
  case Label label =>
    simp only [lift, bind_ok] at run
    split at run
    · rename_i bounded
      obtain ⟨mark, tested, run⟩ := (bind_eq_ok _ _ _).mp run
      cases mark with
      | true => exact keep read run
      | false =>
        change ok ((j, true), v) = ok ((next, changed), out) at run
        cases Result.ok_injective run
        refine ⟨mergeIndexNext inc, [], by simp, .deadLabel label ?_⟩
        intro pc
        constructor
        · intro branch
          exact Bool.noConfusion (Result.ok_injective ((markBranch pc (.Jmp label) label branch rfl bounded).symm.trans tested))
        · intro cc branch
          exact Bool.noConfusion (Result.ok_injective ((markBranch pc (.Jcc cc label) label branch rfl bounded).symm.trans tested))
    · exact keep read run
  case Jmp label =>
    obtain ⟨isNext, follows, run⟩ := (bind_eq_ok _ _ _).mp run
    cases isNext with
    | true =>
      change ok ((j, true), v) = ok ((next, changed), out) at run
      cases Result.ok_injective run
      obtain ⟨destination, spot, span⟩ := label_follows_span follows
      rw [mergeIndexNext inc] at span
      exact ⟨mergeIndexNext inc, [], by simp, .elide label (fun k hit =>
        safe.unique label _ _ spot hit ▸ span)⟩
    | false =>
      simp only [Bool.false_eq_true, ite_false, lift, bind_ok] at run
      split at run
      · rename_i bounded
        obtain ⟨retFlag, trapFlag⟩ := safe.exits _ _ read bounded
        simp only [retFlag, trapFlag, bind_ok, Bool.false_eq_true, ite_false] at run
        exact keep read run
      · exact keep read run
  case Jcc cc yes =>
    obtain ⟨invertible, tested, run⟩ := (bind_eq_ok _ _ _).mp run
    cases invertible with
    | false => exact keep read run
    | true =>
      simp only [ite_true] at run
      split at run
      · rename_i within
        have bounded : j.val < ops.val.length := by simpa using within
        have atNext := List.getElem?_eq_getElem bounded
        rw [slice_index_ok' _ _ _ atNext, bind_ok] at run
        cases op : ops.val[j.val] <;> rw [op] at run
        all_goals try (exact keep read run)
        case Jmp no =>
          obtain ⟨after, advance, run⟩ := (bind_eq_ok _ _ _).mp run
          have jump : ops.val[i.val + 1]? = some (.Jmp no) := by
            rw [← mergeIndexNext inc]
            exact atNext.trans (congrArg some op)
          have afterPc : after.val = i.val + 2 := by
            rw [mergeIndexNext advance, mergeIndexNext inc]
          rw [safe.conditional i.val cc yes no read jump tested after afterPc, bind_ok] at run
          exact keep read run
      · exact keep read run

private theorem simplifyCfgLoopLayout {ops : Slice mach.MachOp}
    {referenced returns traps : alloc.vec.Vec Bool} {out : alloc.vec.Vec mach.MachOp}
    {changed : Bool} (safe : CfgLayoutInput ops referenced.deref returns.deref traps.deref)
    (markBranch : ∀ (pc : Nat) op label, ops.val[pc]? = some op → cfgDirectTarget op = some label →
      UScalar.cast .Usize label < referenced.deref.len →
      referenced.deref.index_usize (UScalar.cast .Usize label) = ok true)
    (run : mach.peephole.simplify_cfg_loop3 ops referenced 0#usize returns traps
      (alloc.vec.Vec.with_capacity mach.MachOp ops.len) false = ok (out, changed)) :
    ∃ map, FinalLayout ops.val out.val map := by
  let body := fun (st : Usize × alloc.vec.Vec mach.MachOp × Bool) =>
    mach.peephole.simplify_cfg_loop3.body ops referenced returns traps st.1 st.2.1 st.2.2
  let I := fun (st : Usize × alloc.vec.Vec mach.MachOp × Bool) =>
    ∃ rows : List (List mach.MachOp), rows.length = st.1.val ∧ st.1.val ≤ ops.val.length ∧
      st.2.1.val = rows.flatten ∧ ∀ pc op chunk, ops.val[pc]? = some op →
        rows[pc]? = some chunk → RewriteRow ops.val pc op chunk
  let Q := fun (res : alloc.vec.Vec mach.MachOp × Bool) => ∃ map, FinalLayout ops.val res.1.val map
  refine loop_success body I Q ?_ ?_ _ _ ⟨[], rfl, Nat.zero_le _, rfl, by simp⟩ run
  · rintro ⟨i, v, before⟩ ⟨j, next, after⟩ ⟨rows, size, _, prior, rel⟩ step
    simp only [body, mach.peephole.simplify_cfg_loop3.body] at step
    split at step
    · rename_i inside
      have bounded : i.val < ops.val.length := by simpa using inside
      have atOp := List.getElem?_eq_getElem bounded
      obtain ⟨⟨⟨_, _⟩, _⟩, rewrite, step⟩ := (bind_eq_ok _ _ _).mp step
      cases Result.ok_injective step
      obtain ⟨inc, chunk, newRows, rule⟩ := rewriteCfgRow safe markBranch atOp rewrite
      refine ⟨rows ++ [chunk], by simp [size, inc], by change j.val ≤ _; omega,
        by rw [List.flatten_append, newRows, prior]; simp, ?_⟩
      intro pc op block read hit
      by_cases within : pc < rows.length
      · rw [List.getElem?_append_left within] at hit
        exact rel pc op block read hit
      · rw [List.getElem?_append_right (Nat.le_of_not_gt within)] at hit
        have atI : pc = i.val := by
          have bound : pc - rows.length < 1 := (List.getElem?_eq_some_iff.mp hit).1
          change rows.length = i.val at size
          omega
        subst pc
        change rows.length = i.val at size
        rw [size, Nat.sub_self] at hit
        cases Option.some.inj hit
        cases Option.some.inj (atOp.symm.trans read)
        exact rule
    · cases Result.ok_injective step
  · rintro ⟨i, v, before⟩ final ⟨rows, size, upper, prior, rel⟩ step
    simp only [body, mach.peephole.simplify_cfg_loop3.body] at step
    split at step
    · obtain ⟨⟨⟨_, _⟩, _⟩, _, step⟩ := (bind_eq_ok _ _ _).mp step
      cases Result.ok_injective step
    · rename_i outside
      cases Result.ok_injective step
      have lower : ops.val.length ≤ i.val := Nat.le_of_not_gt (by simpa using outside)
      refine ⟨rowPC rows, ?_⟩
      rw [prior]
      exact layoutFromRows (size.trans (Nat.le_antisymm upper lower)) rel

/-- The actual tables computed before the CFG rewrite loop. -/
def cfgLayoutTables (ops : Slice mach.MachOp) (tables : Slice mach.JumpTable) (labels : U32) :
    Result (alloc.vec.Vec Bool × alloc.vec.Vec Bool × alloc.vec.Vec Bool) := do
  let n ← lift (UScalar.cast .Usize labels)
  let empty ← alloc.vec.from_elem_global core.clone.CloneBool false n
  let fromTables ← mach.peephole.simplify_cfg_loop0 tables empty 0#usize
  let referenced ← mach.peephole.simplify_cfg_loop1 ops fromTables 0#usize
  let dispatch ← mach.peephole.is_dispatch_table tables labels
  let exits ← mach.peephole.simplify_cfg_loop2 ops 0#usize dispatch empty empty
  ok (referenced, exits.1, exits.2)

/-- Obtain a PC map from a successful production CFG pass whose rewrites
    stay within the one-row fragment. The caller supplies conditions on
    the actual scan tables. The proof derives both the removed rows and
    the map from execution of the extracted loop. -/
theorem simplify_cfg_layout {ops : Slice mach.MachOp} {tables : Slice mach.JumpTable}
    {labels : U32} {out : alloc.vec.Vec mach.MachOp} {changed : Bool}
    (safe : ∀ referenced returns traps,
      cfgLayoutTables ops tables labels = ok (referenced, returns, traps) →
      CfgLayoutInput ops referenced.deref returns.deref traps.deref)
    (run : mach.peephole.simplify_cfg ops tables labels = ok (out, changed)) :
    ∃ map, FinalLayout ops.val out.val map := by
  unfold mach.peephole.simplify_cfg at run
  obtain ⟨n, cast, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨empty, allocEmpty, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨fromTables, tableRefs, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨referenced, branchRefs, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨dispatch, jumpTable, run⟩ := (bind_eq_ok _ _ _).mp run
  rw [allocEmpty, bind_ok] at run
  obtain ⟨⟨returns, traps⟩, classifyExits, run⟩ := (bind_eq_ok _ _ _).mp run
  have computed : cfgLayoutTables ops tables labels = ok (referenced, returns, traps) := by
    simp only [cfgLayoutTables, cast, allocEmpty, tableRefs, branchRefs, jumpTable, classifyExits, bind_ok]
  exact simplifyCfgLoopLayout (safe _ _ _ computed) (cfgBranchMarks branchRefs) run

private def deadLabelRow (remove : U32 → Bool) : mach.MachOp → List mach.MachOp
  | .Label label => if remove label then [] else [.Label label]
  | op => [op]

/-- The operation stream expected when a peephole run only drops the specified
    labels. Branch safety is checked against the input to the peephole pass. -/
def eraseDeadLabels (remove : U32 → Bool) (code : List mach.MachOp) : List mach.MachOp :=
  (code.map (deadLabelRow remove)).flatten

/-- A matching dead-label output determines a relocation for the entire pass. -/
theorem dead_labels_layout {input output : List mach.MachOp} {remove : U32 → Bool}
    (rows : output = eraseDeadLabels remove input)
    (unused : ∀ label, remove label = true → ∀ pc : Nat,
      input[pc]? ≠ some (mach.MachOp.Jmp label) ∧
        ∀ cc, input[pc]? ≠ some (mach.MachOp.Jcc cc label)) :
    ∃ pcMap, FinalLayout input output pcMap := by
  subst output
  refine ⟨rowPC (input.map (deadLabelRow remove)), layoutFromRows (List.length_map _) ?_⟩
  intro pc op chunk atOp atChunk
  rw [List.getElem?_map, atOp] at atChunk
  cases Option.some.inj atChunk
  cases op <;> try exact .keep _
  case Label label =>
    by_cases selected : remove label = true
    · simpa only [deadLabelRow, ite_eq_left selected] using
        (RewriteRow.deadLabel (input := input) (pc := pc) label (unused label selected))
    · simpa only [deadLabelRow, ite_eq_right selected] using
        (RewriteRow.keep (input := input) (pc := pc) (.Label label))

/-- Propagation appends a new exit at the end of the stream. Every
    existing instruction and label keeps its position. -/
theorem append_propagation_layout {ops out : alloc.vec.Vec mach.MachOp}
    {needed : Bool} {label : U32} {reg : U8} {frame : U32}
    (run : mach.append_propagation ops needed label reg frame = ok out) :
    FinalLayout ops.val out.val id := by
  have preserved (pc : Nat) (op : mach.MachOp) (atOp : ops.val[pc]? = some op) :
      out.val[pc]? = some op := by
    cases needed with
    | false =>
      change ok ops = ok out at run
      rw [← Result.ok_injective run]
      exact atOp
    | true =>
      simp only [mach.append_propagation, ite_true] at run
      obtain ⟨labelled, labelRun, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨loaded, loadRun, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨framed, frameRun, run⟩ := (bind_eq_ok _ _ _).mp run
      rw [push_ok _ _ _ run, push_ok _ _ _ frameRun, push_ok _ _ _ loadRun, push_ok _ _ _ labelRun]
      rw [List.append_assoc, List.append_assoc, List.append_assoc,
        List.getElem?_append_left (List.getElem?_eq_some_iff.mp atOp).1]
      exact atOp
  exact ⟨rfl, fun _ _ read => .keep (preserved _ _ read) rfl,
    fun _ _ _ _ _ hit => preserved _ _ hit,
    fun _ _ read => .inl ⟨preserved _ _ read, fun _ hit => preserved _ _ hit⟩⟩

private theorem unrenumbered_layout_input
    {merged propagated : alloc.vec.Vec mach.MachOp}
    {points mapped : alloc.vec.Vec mach.MachSafepoint} {skipped : Slice U32}
    {renumbered : Slice mach.MachOp} {label frame : U32} {reg : U8}
    (empty : skipped.val = [])
    (propagate : mach.append_propagation merged false label reg frame = ok propagated)
    (omitRun : mach.omit_safepoints propagated.deref_mut.1 points skipped = ok (renumbered, mapped)) :
    propagated.deref_mut.2 renumbered = merged := by
  change ok merged = ok propagated at propagate
  cases Result.ok_injective propagate
  have noSkipped : core.slice.Slice.is_empty skipped = ok true := by
    change ok (decide (skipped.val.length = 0)) = _
    simp [empty]
  simp only [mach.omit_safepoints, noSkipped, bind_ok, ite_true] at omitRun
  have same : merged.deref_mut.1 = renumbered :=
    congrArg Prod.fst (Result.ok_injective omitRun)
  rw [← same]
  rfl

/-- Layouts on either side of the actual peephole invocation. -/
theorem FunctionPostprocess.peephole_layouts
    {s selected : mach.Sel} {merged : alloc.vec.Vec mach.MachOp}
    {points : alloc.vec.Vec mach.MachSafepoint} {out : mach.PhysMachFunction}
    {framed pruned forwarded cleaned : alloc.vec.Vec mach.MachOp}
    {tables : Slice mach.JumpTable} {labels : U32}
    (post : FunctionPostprocess s selected merged points out)
    (unusedPropagation : selected.propagate_used = false)
    (noSkipped : selected.skipped_safepoints.val = [])
    (frame : finishSelectedFrame s out.saved_csr_mask merged = ok (out.frame_size, framed))
    (unique : ∀ label i j, LabelAt framed.val label i → LabelAt framed.val label j → i = j)
    (elision : mach.peephole.elide_fallthrough_jmps framed.deref = ok pruned)
    (forwarding : mach.forward_spill_loads pruned.deref s.ri selected.rejoin.deref selected.next_label
      selected.jump_tables.deref = ok forwarded)
    (spill : pruned.val = forwarded.val)
    (peephole : mach.peephole.run forwarded.deref selected.jump_tables.deref_mut.1 selected.next_label
      s.ri s.target = ok (cleaned, tables, labels))
    : (∃ map, FinalLayout framed.val forwarded.val map) ∧
      (∃ map, FinalLayout cleaned.val out.ops.val map) := by
  obtain ⟨ret, propagated, renumbered, framed', pruned', forwarded', cleaned', tables', labels',
    _, propagate, renumber, prepared, elide, forward, clean, barrier, _, _⟩ := post.stages
  rw [unusedPropagation] at propagate
  rw [unrenumbered_layout_input (by simpa only [deref_val] using noSkipped) propagate renumber] at prepared
  have frameRows := (Prod.mk.inj (Result.ok_injective (frame.symm.trans prepared))).2
  subst framed'
  cases Result.ok_injective (elision.symm.trans elide)
  cases Result.ok_injective (forwarding.symm.trans forward)
  cases Result.ok_injective (peephole.symm.trans clean)
  obtain ⟨em, elided⟩ := elide_fallthrough_jmps_layout (by simpa only [deref_val] using unique) elision
  rw [deref_val, spill] at elided
  exact ⟨⟨em, elided⟩, target_barriers_layout barrier⟩

/-- Compose the actual elision, spill forwarding, peephole, and barrier outputs
    for functions whose spill pass preserves the operation stream and whose
    peephole pass erases only unreferenced labels. -/
theorem FunctionPostprocess.layout_of_label_cleanup
    {s selected : mach.Sel} {merged : alloc.vec.Vec mach.MachOp}
    {points : alloc.vec.Vec mach.MachSafepoint} {out : mach.PhysMachFunction}
    {framed pruned forwarded cleaned : alloc.vec.Vec mach.MachOp}
    {tables : Slice mach.JumpTable} {labels : U32} {remove : U32 → Bool}
    (post : FunctionPostprocess s selected merged points out)
    (unusedPropagation : selected.propagate_used = false)
    (noSkipped : selected.skipped_safepoints.val = [])
    (frame : finishSelectedFrame s out.saved_csr_mask merged = ok (out.frame_size, framed))
    (unique : ∀ label i j, LabelAt framed.val label i → LabelAt framed.val label j → i = j)
    (elision : mach.peephole.elide_fallthrough_jmps framed.deref = ok pruned)
    (forwarding : mach.forward_spill_loads pruned.deref s.ri selected.rejoin.deref selected.next_label
      selected.jump_tables.deref = ok forwarded)
    (spill : pruned.val = forwarded.val)
    (peephole : mach.peephole.run forwarded.deref selected.jump_tables.deref_mut.1 selected.next_label
      s.ri s.target = ok (cleaned, tables, labels))
    (cleanup : cleaned.val = eraseDeadLabels remove forwarded.val)
    (unused : ∀ label, remove label = true → ∀ pc : Nat,
      forwarded.val[pc]? ≠ some (mach.MachOp.Jmp label) ∧
        ∀ cc, forwarded.val[pc]? ≠ some (mach.MachOp.Jcc cc label)) :
    ∃ pcMap, FinalLayout framed.val out.ops.val pcMap := by
  obtain ⟨⟨em, elided⟩, ⟨bm, blocked⟩⟩ :=
    post.peephole_layouts unusedPropagation noSkipped frame unique elision forwarding spill peephole
  obtain ⟨cm, cleaned⟩ := dead_labels_layout cleanup unused
  exact ⟨bm ∘ (cm ∘ em), (elided.trans cleaned).trans blocked⟩

end BeamcProofs.Mach.SelectRefinement
