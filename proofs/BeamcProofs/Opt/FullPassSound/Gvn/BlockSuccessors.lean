import BeamcProofs.Opt.FullPassSound.Gvn.Successors

namespace BeamcProofs.Opt.FullPassSound.Gvn

open Aeneas Aeneas.Std Result ControlFlow
open BeamcCore.Opt
open BeamcProofs.Ssa (add1_ok bind_eq_ok edgeOf push_ok termTargets vidx_ok)
open Extracted (loop_partial)

private abbrev Nodes := alloc.vec.Vec U32
private abbrev Rows := alloc.vec.Vec Nodes

private theorem push_destination {state next : opt.cfg.Dedup} {row result : Nodes}
    {limit dest : U32} (valid : DedupRow state row.val)
    (run : (if dest < limit then state.push row dest else ok (state, row)) = ok (next, result)) :
    DedupRow next result.val ∧
      ∀ queried, queried ∈ result.val ↔ queried ∈ row.val ∨ (queried = dest ∧ queried < limit) := by
  by_cases inBounds : dest < limit
  · rw [ite_eq_left inBounds] at run
    obtain ⟨actual, same, stamped, members⟩ :=
      production_dedup_push (earlier := []) valid rfl run
    have located : result.val = actual := same
    rw [located]
    refine ⟨stamped, fun queried => ?_⟩
    rw [members]
    by_cases same : queried = dest <;> simp [same, inBounds]
  · rw [ite_eq_right inBounds] at run
    cases Result.ok_injective run
    refine ⟨valid, fun queried => ?_⟩
    by_cases same : queried = dest <;> simp [same, inBounds]

private theorem switch_successors {cases : alloc.vec.Vec ssa.SwitchCase} {limit : U32}
    {state done : opt.cfg.Dedup} {inRow outRow : Nodes}
    (valid : DedupRow state inRow.val)
    (run : opt.cfg.push_term_succs_loop cases limit state inRow 0#usize = ok (done, outRow)) :
    DedupRow done outRow.val ∧ ∀ target, target ∈ outRow.val ↔
      target ∈ inRow.val ∨ (target < limit ∧ ∃ arm ∈ cases.val, arm.target = target) := by
  unfold opt.cfg.push_term_succs_loop at run
  refine loop_partial _
    (fun (state, row, i) => DedupRow state row.val ∧ ∀ target, target ∈ row.val ↔
      target ∈ inRow.val ∨ (target < limit ∧ ∃ arm ∈ cases.val.take i.val, arm.target = target))
    (fun (state, row) => DedupRow state row.val ∧ ∀ target, target ∈ row.val ↔
      target ∈ inRow.val ∨ (target < limit ∧ ∃ arm ∈ cases.val, arm.target = target))
    ?_ _ ⟨valid, by simp⟩ _ run
  rintro ⟨current, row, i⟩ ⟨dedup, inv⟩
  constructor
  · rintro ⟨output, edges⟩ finished
    simp only [opt.cfg.push_term_succs_loop.body] at finished
    split at finished
    · simp [bind_eq_ok] at finished
    · rename_i stop
      have past : cases.val.length ≤ i.val := by simpa using stop
      cases Result.ok_injective finished
      exact ⟨dedup, by simpa only [List.take_of_length_le past] using inv⟩
  · rintro ⟨output, edges, next⟩ step
    simp only [opt.cfg.push_term_succs_loop.body] at step
    split at step
    swap
    · cases Result.ok_injective step
    rw [bind_eq_ok] at step
    obtain ⟨arm, lookup, step⟩ := step
    rw [bind_eq_ok] at step
    obtain ⟨⟨updated, added⟩, push, step⟩ := step
    change Std.bind (i + 1#usize) _ = _ at step
    rw [bind_eq_ok] at step
    obtain ⟨advance, inc, step⟩ := step
    cases Result.ok_injective step
    obtain ⟨inside, equals⟩ := vidx_ok _ _ _ lookup
    obtain ⟨marks, relation⟩ := push_destination dedup push
    refine ⟨marks, fun target => ?_⟩
    rw [relation, inv, add1_ok _ _ inc, List.take_succ_eq_append_getElem inside, ← equals]
    simp only [List.mem_append, List.mem_singleton]
    aesop

private theorem terminator_successors {term : ssa.SsaTerm} {limit : U32}
    {state done : opt.cfg.Dedup} {inRow outRow : Nodes}
    (valid : DedupRow state inRow.val)
    (run : opt.cfg.push_term_succs term limit state inRow = ok (done, outRow)) :
    DedupRow done outRow.val ∧ ∀ target, target ∈ outRow.val ↔
      target ∈ inRow.val ∨ (target < limit ∧ target ∈ termTargets term) := by
  cases term <;> simp only [opt.cfg.push_term_succs] at run
  all_goals
    try
      cases Result.ok_injective run
      exact ⟨valid, by simp [termTargets]⟩
  case Jump =>
    obtain ⟨marks, relation⟩ := push_destination valid run
    exact ⟨marks, by simpa only [termTargets, List.mem_singleton, and_comm] using relation⟩
  case Branch =>
    rw [bind_eq_ok] at run
    obtain ⟨⟨middle, first⟩, push, run⟩ := run
    obtain ⟨marks, yes⟩ := push_destination valid push
    obtain ⟨dedup, no⟩ := push_destination marks run
    refine ⟨dedup, fun target => ?_⟩
    rw [no, yes]
    simp only [termTargets, List.mem_cons, List.not_mem_nil, or_false]
    tauto
  case Switch =>
    rw [bind_eq_ok] at run
    obtain ⟨⟨middle, allCases⟩, scanned, run⟩ := run
    obtain ⟨marks, casesMatch⟩ := switch_successors valid scanned
    obtain ⟨dedup, withDefault⟩ := push_destination marks run
    refine ⟨dedup, fun target => ?_⟩
    rw [withDefault, casesMatch]
    simp only [termTargets, List.mem_append, List.mem_singleton, List.mem_map]
    aesop

def blockSideExit (b : ssa.SsaBlock) (target : U32) : Prop :=
  ∃ inst ∈ b.instrs.val, edgeOf inst = some target

private theorem side_successors {block : ssa.SsaBlock} {limit : U32}
    {start finish : opt.cfg.Dedup} {initial final : Nodes} {term : ssa.SsaTerm}
    (valid : DedupRow start initial.val)
    (run : opt.cfg.push_block_succs_loop start initial limit block 0#usize = ok (finish, final, term)) :
    term = block.term ∧ DedupRow finish final.val ∧ ∀ target, target ∈ final.val ↔
      target ∈ initial.val ∨ (target < limit ∧ blockSideExit block target) := by
  unfold opt.cfg.push_block_succs_loop at run
  refine loop_partial _
    (fun (state, row, i) => DedupRow state row.val ∧ ∀ target, target ∈ row.val ↔
      target ∈ initial.val ∨ (target < limit ∧
        ∃ inst ∈ block.instrs.val.take i.val, edgeOf inst = some target))
    (fun (state, row, out) => out = block.term ∧ DedupRow state row.val ∧ ∀ target,
      target ∈ row.val ↔ target ∈ initial.val ∨ (target < limit ∧ blockSideExit block target))
    ?_ _ ⟨valid, by simp⟩ _ run
  rintro ⟨current, row, i⟩ ⟨dedup, inv⟩
  constructor
  · rintro ⟨output, edges, term⟩ finished
    simp only [opt.cfg.push_block_succs_loop.body] at finished
    split at finished
    · simp [bind_eq_ok] at finished
    · rename_i stop
      have past : block.instrs.val.length ≤ i.val := by simpa using stop
      cases Result.ok_injective finished
      exact ⟨rfl, dedup, by simpa only [List.take_of_length_le past, blockSideExit] using inv⟩
  · rintro ⟨output, edges, next⟩ step
    simp only [opt.cfg.push_block_succs_loop.body] at step
    split at step
    swap
    · cases Result.ok_injective step
    rw [bind_eq_ok] at step
    obtain ⟨instruction, lookup, step⟩ := step
    have exit : opt.ir.instr_side_exit instruction = ok (edgeOf instruction) := by
      cases instruction <;> rfl
    rw [exit, bind_ok, bind_eq_ok] at step
    obtain ⟨⟨successors, grown⟩, pushed, step⟩ := step
    change Std.bind (i + 1#usize) _ = _ at step
    rw [bind_eq_ok] at step
    obtain ⟨advance, inc, step⟩ := step
    cases Result.ok_injective step
    obtain ⟨inside, atInst⟩ := vidx_ok _ _ _ lookup
    have new (target : U32) :
        (∃ item ∈ block.instrs.val.take next.val, edgeOf item = some target) ↔
          (∃ item ∈ block.instrs.val.take i.val, edgeOf item = some target) ∨
            edgeOf instruction = some target := by
      rw [add1_ok _ _ inc, List.take_succ_eq_append_getElem inside, ← atInst]
      simp only [List.mem_append, List.mem_singleton]
      aesop
    cases observed : edgeOf instruction with
    | none =>
      rw [observed] at pushed
      cases Result.ok_injective pushed
      exact ⟨dedup, by intro target; rw [inv, new, observed]; simp⟩
    | some dest =>
      rw [observed] at pushed
      obtain ⟨marks, relation⟩ := push_destination dedup pushed
      refine ⟨marks, fun target => ?_⟩
      rw [relation, inv, new, observed, Option.some.injEq]
      aesop

private theorem one_successor_row {f : ssa.SsaFunction} {i : Usize}
    {start finish : opt.cfg.Dedup} {output : Nodes} {previous : List U32}
    (valid : DedupRow start previous)
    (run : opt.cfg.block_succs_dedup f i start = ok (output, finish)) :
    DedupRow finish output.val ∧ ∃ block, f.blocks.val[i.val]? = some block ∧
      ∀ target, target ∈ output.val ↔
        target < UScalar.cast .U32 f.blocks.len ∧
          (blockSideExit block target ∨ target ∈ termTargets block.term) := by
  simp only [opt.cfg.block_succs_dedup, opt.cfg.push_block_succs, lift, bind_ok, bind_eq_ok] at run
  obtain ⟨next, reset, ⟨result, row⟩, rest, completed⟩ := run
  cases Result.ok_injective completed
  obtain ⟨block, read, rest⟩ := rest
  obtain ⟨⟨marks, sideEdges, term⟩, sides, rest⟩ := rest
  obtain ⟨rfl, sideMarks, members⟩ := side_successors (production_dedup_next valid reset) sides
  obtain ⟨dedup, total⟩ := terminator_successors sideMarks rest
  obtain ⟨bound, equal⟩ := vidx_ok _ _ _ read
  refine ⟨dedup, block, List.getElem?_eq_some_iff.mpr ⟨bound, equal.symm⟩, fun target => ?_⟩
  rw [total, members]
  simp only [show (alloc.vec.Vec.new U32).val = [] from rfl, List.not_mem_nil, false_or]
  tauto

/-- The actual block graph has a row for each block and records every
in-range normal or instruction-side destination. -/
theorem production_block_successors {f : ssa.SsaFunction} {succs : Rows}
    (run : opt.cfg.all_succs f = ok succs) :
    succs.val.length = f.blocks.val.length ∧
    ∀ (i : Nat) (row : Nodes), succs.val[i]? = some row → ∃ block, f.blocks.val[i]? = some block ∧
      ∀ target, target ∈ row.val ↔
        target < UScalar.cast .U32 f.blocks.len ∧
          (blockSideExit block target ∨ target ∈ termTargets block.term) := by
  simp only [opt.cfg.all_succs, bind_eq_ok] at run
  obtain ⟨initial, allocated, run⟩ := run
  let Records (rows : Rows) := ∀ (i : Nat) (row : Nodes), rows.val[i]? = some row →
    ∃ block, f.blocks.val[i]? = some block ∧ ∀ target, target ∈ row.val ↔
      target < UScalar.cast .U32 f.blocks.len ∧
        (blockSideExit block target ∨ target ∈ termTargets block.term)
  unfold opt.cfg.all_succs_loop at run
  refine loop_partial _
    (fun (rows, state, i) => rows.val.length = i.val ∧ i.val ≤ f.blocks.val.length ∧
      (∃ prev, DedupRow state prev) ∧ Records rows)
    (fun rows => rows.val.length = f.blocks.val.length ∧ Records rows) ?_ _ ?_ _ run
  · rintro ⟨rows, state, i⟩ ⟨length, bounded, ⟨prev, stamped⟩, entries⟩
    constructor
    · intro output completed
      simp only [opt.cfg.all_succs_loop.body] at completed
      split at completed
      · simp [bind_eq_ok] at completed
      · rename_i stop
        cases Result.ok_injective completed
        have done : i.val = f.blocks.val.length :=
          Nat.le_antisymm bounded (Nat.le_of_not_gt (by simpa using stop))
        exact ⟨length.trans done, entries⟩
    · rintro ⟨output, nextState, following⟩ step
      simp only [opt.cfg.all_succs_loop.body] at step
      split at step
      swap
      · cases Result.ok_injective step
      rw [bind_eq_ok] at step
      obtain ⟨⟨out, returned⟩, row, step⟩ := step
      change Std.bind (alloc.vec.Vec.push rows out) _ = _ at step
      rw [bind_eq_ok] at step
      obtain ⟨updated, pushed, step⟩ := step
      rw [bind_eq_ok] at step
      obtain ⟨advance, inc, step⟩ := step
      cases Result.ok_injective step
      obtain ⟨marks, block, atBlock, relation⟩ := one_successor_row (f := f) stamped row
      have earlier := push_ok _ _ _ pushed
      have advance := add1_ok _ _ inc
      refine ⟨by simp only [earlier, List.length_append, List.length_singleton, length, advance],
        ?_, ⟨out.val, marks⟩, ?_⟩
      · have inside := (List.getElem?_eq_some_iff.mp atBlock).1
        omega
      · intro j seen found
        rw [earlier] at found
        by_cases old : j < rows.val.length
        · rw [List.getElem?_append_left old] at found
          exact entries j seen found
        · have here : j = rows.val.length := by
            have bound := (List.getElem?_eq_some_iff.mp found).1
            simp only [List.length_append, List.length_singleton] at bound
            omega
          subst j
          rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self] at found
          have equal := Option.some.inj found
          subst seen
          exact ⟨block, length ▸ atBlock, relation⟩
  · refine ⟨rfl, by simp, ⟨[], production_dedup_new allocated⟩, ?_⟩
    intro i row found
    change ([] : List Nodes)[i]? = some row at found
    simp at found

end BeamcProofs.Opt.FullPassSound.Gvn
