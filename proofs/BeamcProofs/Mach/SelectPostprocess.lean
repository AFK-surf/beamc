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
  | elide (label : U32) (next : ∀ k, LabelAt input label k → k = pc + 1) :
      RewriteRow input pc (.Jmp label) []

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
  refine ⟨rfl, ?_, ?_, ?_⟩
  · intro pc op read
    obtain ⟨chunk, found, row⟩ := chunkAt pc op read
    cases row with
    | keep => exact .keep (atChunkHead found) (rowNext found)
    | barrier _ allowed =>
      have emitted := atChunkHead found
      cases allowed with
      | jump => exact .keepJump emitted
      | direct => exact .tailDirect emitted
      | indirect => exact .tailIndirect emitted
      | ret => exact .stop emitted
    | elide =>
      apply FinalOp.omitJump
      simpa only [List.length_nil, Nat.add_zero] using rowNext found
  · intro _ k label _ atLabel
    obtain ⟨chunk, found, row⟩ := chunkAt k (.Label label) atLabel
    cases row with
    | keep => exact atChunkHead found
    | barrier _ allowed => cases allowed
  · intro pc k label read omitted atLabel
    obtain ⟨chunk, found, row⟩ := chunkAt pc (.Jmp label) read
    cases row with
    | keep =>
      have next := rowNext found
      simp only [List.length_singleton] at next
      omega
    | barrier =>
      have next := rowNext found
      simp only [List.length_cons, List.length_nil] at next
      omega
    | elide _ next =>
      rw [next k atLabel, omitted]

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
    exact ⟨id, rfl, fun _ _ read => .keep read rfl, fun _ _ _ _ hit => hit,
      fun pc _ _ _ noStep _ => by change pc + 1 = pc at noStep; omega⟩
  | true =>
    change mach.sls_barriers ops.deref = ok out at run
    unfold mach.sls_barriers at run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨cold, _, run⟩ := (bind_eq_ok _ _ _).mp run
    unfold mach.sls_barriers_from at run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    simpa only [deref_val] using rewriteStream rfl (fun read hit => barrierRow (cold := cold) read hit) run

/-- Success of the extracted elision pass gives a layout whenever each
    eliminated jump targets the next opcode and that label is unique.
    The next-opcode condition concerns only jumps that the pass removes. -/
theorem elide_fallthrough_jmps_layout {ops : Slice mach.MachOp}
    {out : alloc.vec.Vec mach.MachOp}
    (adjacent : ∀ i label, ops.val[i.val]? = some (.Jmp label) →
      mach.peephole.is_fallthrough_jmp ops i = ok true → LabelAt ops.val label (i.val + 1))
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
      exact ⟨[], by simp, .elide label (fun k hit => unique label k _ hit (adjacent i label atOp tested))⟩
  apply rewriteStream (update := update)
    (initial := alloc.vec.Vec.with_capacity mach.MachOp ops.len) rfl step
  unfold mach.peephole.elide_fallthrough_jmps mach.peephole.elide_fallthrough_jmps_loop at run
  convert run using 2
  funext ⟨v, i⟩
  simp only [mach.peephole.elide_fallthrough_jmps_loop.body, update, Aeneas.Std.bind_assoc,
    bind_tc_eq]

end BeamcProofs.Mach.SelectRefinement
