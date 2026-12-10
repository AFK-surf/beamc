import BeamcProofs.Opt.Extracted.CoreToFullSsaExt
import BeamcProofs.Opt.FullPassSound.Gvn.ReferenceCfg

/-!
# Where each row of `functionExt` sits

The layout facts of the full-form translation, the counterpart of
`Gvn.ReferenceFunctionCode` and `Gvn.lowered_function_position` for the
reference translation. A block of `n` instructions takes `n + 1` rows starting
at `blockPc`: its instructions, then its terminator. The instruction at index
`k` sees the block's resume edge only when it is the last one (`resumeAt`).

`ExtFunctionCode` packs a function's translated rows with where they are read
in a linked program; `instruction_at`, `terminator_at`, `functionExt_position`
and `functionExt_size` are the facts the pass proofs read rows through.
-/

namespace BeamcProofs.Opt.Extracted.CoreToFullSsa

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open Spec FullMachine FullSsa
open BeamcProofs.Opt.FullPassSound (FunctionCfg)
open BeamcProofs.Opt.FullPassSound.Gvn (instructionCount instructionCount_cons fold_blockPc)

/-- The resume edge the instruction at `index` of block `b` sees: the block's
`Jump` edge for the last instruction, none otherwise (`bodyExt`). -/
def resumeAt (f : ssa.SsaFunction) (base : Nat) (entry : List ssa.ValId) (b : ssa.SsaBlock)
    (index : Nat) : Option Edge :=
  if index + 1 = b.instrs.val.length then resumeEdge f base entry b.term else none

/-! ## Blocks -/

theorem bodyExt_rows {names : List String} {f : ssa.SsaFunction} {base : Nat}
    {entry : List ssa.ValId} {link : Link} {resume : Option Edge} :
    ∀ {instrs : List ssa.SsaInstr} {rows : List Block},
      bodyExt names f base entry link resume instrs = some rows →
      rows.length = instrs.length ∧
      ∀ index, (∀ i, instrs[index]? = some i → ∃ row, rows[index]? = some row ∧
          instrExt names f base entry i link (if index + 1 = instrs.length then resume else none) =
            some row) ∧
        (∀ row, rows[index]? = some row → ∃ i, instrs[index]? = some i ∧
          instrExt names f base entry i link (if index + 1 = instrs.length then resume else none) =
            some row)
  | [], rows, run => by
    simp only [bodyExt, Option.some.injEq] at run
    subst run
    simp
  | i :: rest, rows, run => by
    unfold bodyExt at run
    cases first : instrExt names f base entry i link (if rest.isEmpty then resume else none) with
    | none => rw [first] at run; cases run
    | some row =>
      cases later : bodyExt names f base entry link resume rest with
      | none => rw [first, later] at run; cases run
      | some tail =>
        rw [first, later] at run
        simp only [Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq] at run
        subst run
        obtain ⟨length, ih⟩ := bodyExt_rows later
        refine ⟨by simp [length], fun index => ?_⟩
        cases index with
        | zero =>
          have last : (0 + 1 = (i :: rest).length) = (rest.isEmpty = true) := by
            cases rest <;> simp
          simp only [List.getElem?_cons_zero, Option.some.injEq, last]
          exact ⟨fun _ same => ⟨row, rfl, same ▸ first⟩, fun _ same => ⟨i, rfl, same ▸ first⟩⟩
        | succ index =>
          have shift : (index + 1 + 1 = (i :: rest).length) = (index + 1 = rest.length) := by
            simp
          simp only [List.getElem?_cons_succ, shift]
          exact ih index

theorem blockExt_rows {names : List String} {f : ssa.SsaFunction} {base : Nat}
    {entry : List ssa.ValId} {link : Link} {b : ssa.SsaBlock} {index : Nat} {rows : List Block}
    (run : blockExt names f base entry link b index = some rows) :
    rows.length = b.instrs.val.length + 1 ∧
    (∀ k i, b.instrs.val[k]? = some i → ∃ row, rows[k]? = some row ∧
      instrExt names f base entry i link (resumeAt f base entry b k) = some row) ∧
    (∀ k row, rows[k]? = some row →
      (∃ i, b.instrs.val[k]? = some i ∧
        instrExt names f base entry i link (resumeAt f base entry b k) = some row) ∨
      (k = b.instrs.val.length ∧
        termBlockExt f base entry b.term link (blockPc f base index + b.instrs.val.length) = some row)) := by
  simp only [blockExt, Option.bind_eq_bind] at run
  cases body : bodyExt names f base entry link (resumeEdge f base entry b.term) b.instrs.val with
  | none => simp [body] at run
  | some instrRows =>
    cases tail : termBlockExt f base entry b.term link (blockPc f base index + b.instrs.val.length) with
    | none => simp [body, tail] at run
    | some last =>
      simp only [body, tail, Option.bind_some, pure, Option.some.injEq] at run
      subst run
      obtain ⟨length, rows⟩ := bodyExt_rows body
      refine ⟨by simp [length], fun k i read => ?_, fun k row read => ?_⟩
      · obtain ⟨row, at_, translated⟩ := (rows k).1 i read
        have inside := (List.getElem?_eq_some_iff.mp at_).1
        exact ⟨row, by rw [List.getElem?_append_left inside, at_], translated⟩
      · by_cases inside : k < instrRows.length
        · rw [List.getElem?_append_left inside] at read
          exact .inl ((rows k).2 row read)
        · rw [List.getElem?_append_right (Nat.le_of_not_gt inside)] at read
          have bound := (List.getElem?_eq_some_iff.mp read).1
          simp only [List.length_singleton] at bound
          have zero : k - instrRows.length = 0 := by omega
          rw [zero, List.getElem?_cons_zero, Option.some.injEq] at read
          exact .inr ⟨by omega, by rw [← read] <;> exact tail⟩

/-! ## Functions -/

/-- The row offset of block `n` of `blocks`. -/
private def rowOffset (blocks : List ssa.SsaBlock) (n : Nat) : Nat :=
  instructionCount (blocks.take n) + n

private theorem flatten_rows {names : List String} {f : ssa.SsaFunction} {base : Nat}
    {entry : List ssa.ValId} {link : Link} :
    ∀ {blocks : List ssa.SsaBlock} {start : Nat} {output : List (List Block)},
      List.Forall₂ (fun (pair : ssa.SsaBlock × Nat) rows =>
        blockExt names f base entry link pair.1 pair.2 = some rows) (blocks.zipIdx start) output →
      output.flatten.length = instructionCount blocks + blocks.length ∧
      (∀ n b, blocks[n]? = some b → ∃ rows, blockExt names f base entry link b (start + n) = some rows ∧
        ∀ m < rows.length, output.flatten[rowOffset blocks n + m]? = rows[m]?) ∧
      (∀ offset row, output.flatten[offset]? = some row → ∃ n b rows m,
        blocks[n]? = some b ∧ blockExt names f base entry link b (start + n) = some rows ∧
        offset = rowOffset blocks n + m ∧ rows[m]? = some row)
  | [], start, output, related => by
    cases related
    simp [instructionCount]
  | b :: rest, start, output, related => by
    cases related with
    | cons here later =>
      rename_i rows tail
      obtain ⟨length, at_, origin⟩ := flatten_rows later
      have width : rows.length = b.instrs.val.length + 1 := (blockExt_rows here).1
      refine ⟨?_, fun n c read => ?_, fun offset row read => ?_⟩
      · simp only [List.flatten_cons, List.length_append, length, width, instructionCount_cons,
          List.length_cons]
        omega
      · cases n with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at read
          subst read
          refine ⟨rows, by simpa using here, fun m inside => ?_⟩
          simp only [rowOffset, List.take_zero, instructionCount, List.map_nil, List.sum_nil,
            Nat.add_zero, Nat.zero_add, List.flatten_cons]
          rw [List.getElem?_append_left inside]
        | succ n =>
          simp only [List.getElem?_cons_succ] at read
          obtain ⟨found, run, lookup⟩ := at_ n c read
          refine ⟨found, by simpa [Nat.add_assoc, Nat.add_comm 1 n] using run, fun m inside => ?_⟩
          have shift : rowOffset (b :: rest) (n + 1) + m = rows.length + (rowOffset rest n + m) := by
            simp only [rowOffset, List.take_succ_cons, instructionCount_cons, width]
            omega
          rw [shift, List.flatten_cons, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]
          exact lookup m inside
      · rw [List.flatten_cons] at read
        by_cases inside : offset < rows.length
        · rw [List.getElem?_append_left inside] at read
          exact ⟨0, b, rows, offset, rfl, by simpa using here,
            by simp [rowOffset, instructionCount], read⟩
        · rw [List.getElem?_append_right (Nat.le_of_not_gt inside)] at read
          obtain ⟨n, c, found, m, cAt, run, at', rowAt⟩ := origin _ _ read
          refine ⟨n + 1, c, found, m, by simpa using cAt,
            by simpa [Nat.add_assoc, Nat.add_comm 1 n] using run, ?_, rowAt⟩
          simp only [rowOffset, List.take_succ_cons, instructionCount_cons, width] at at' ⊢
          omega

private theorem functionExt_run {names : List String} {f : ssa.SsaFunction} {base : Nat}
    {link : Link} {compiled : Array Block} {entry : ssa.SsaBlock}
    (head : f.blocks.val.head? = some entry)
    (run : functionExt names f base link = some compiled) :
    ∃ output, List.Forall₂ (fun (pair : ssa.SsaBlock × Nat) rows =>
        blockExt names f base entry.params.val link pair.1 pair.2 = some rows)
        (f.blocks.val.zipIdx 0) output ∧ compiled = output.flatten.toArray := by
  simp only [functionExt, head, Option.bind_eq_bind, Option.bind_some] at run
  cases lowered : f.blocks.val.zipIdx.mapM (fun (pair : ssa.SsaBlock × Nat) =>
      blockExt names f base entry.params.val link pair.1 pair.2) with
  | none => simp [lowered] at run
  | some output =>
    simp only [lowered, Option.bind_some, pure, Option.some.injEq] at run
    exact ⟨output, List.mapM_eq_some_iff_forall₂.mp lowered, run.symm⟩

private theorem rowOffset_blockPc (f : ssa.SsaFunction) (base n : Nat) (inside : n ≤ f.blocks.val.length) :
    blockPc f base n = base + rowOffset f.blocks.val n := by
  unfold blockPc rowOffset
  rw [fold_blockPc, List.length_take, Nat.min_eq_left inside]
  omega

/-- A function of `n` instructions in `k` blocks takes `n + k` rows. -/
theorem functionExt_size {names : List String} {f : ssa.SsaFunction} {base : Nat}
    {link : Link} {compiled : Array Block} {entry : ssa.SsaBlock}
    (head : f.blocks.val.head? = some entry)
    (run : functionExt names f base link = some compiled) :
    compiled.size = instructionCount f.blocks.val + f.blocks.val.length := by
  obtain ⟨output, related, rfl⟩ := functionExt_run head run
  simpa using (flatten_rows related).1

/-- Each row of a translated function is an instruction or the terminator of
one source block, at the block's `blockPc` plus its index. -/
theorem functionExt_position {names : List String} {f : ssa.SsaFunction} {base : Nat}
    {link : Link} {compiled : Array Block} {entry : ssa.SsaBlock} {offset : Nat} {actual : Block}
    (head : f.blocks.val.head? = some entry)
    (run : functionExt names f base link = some compiled)
    (atOffset : compiled[offset]? = some actual) :
    ∃ row block index, f.blocks.val[row]? = some block ∧
      base + offset = blockPc f base row + index ∧
      ((∃ i, block.instrs.val[index]? = some i ∧
          instrExt names f base entry.params.val i link (resumeAt f base entry.params.val block index) =
            some actual) ∨
       (index = block.instrs.val.length ∧
          termBlockExt f base entry.params.val block.term link (base + offset) = some actual)) := by
  obtain ⟨output, related, rfl⟩ := functionExt_run head run
  rw [List.getElem?_toArray] at atOffset
  obtain ⟨n, b, rows, m, read, rowRun, at_, rowAt⟩ := (flatten_rows related).2.2 _ _ atOffset
  have inside := (List.getElem?_eq_some_iff.mp read).1
  have pc := rowOffset_blockPc f base n inside.le
  refine ⟨n, b, m, read, by rw [pc, at_]; omega, ?_⟩
  rcases (blockExt_rows rowRun).2.2 m actual rowAt with instruction | terminator
  · exact .inl (by simpa using instruction)
  · refine .inr ⟨terminator.1, ?_⟩
    have same : base + offset = blockPc f base n + b.instrs.val.length := by
      rw [pc, at_, terminator.1]; omega
    rw [same]
    simpa using terminator.2

/-! ## When a function translates -/

private theorem mapM_some_of_members {α β : Type} {items : List α} {translate : α → Option β}
    (success : ∀ item ∈ items, ∃ code, translate item = some code) :
    ∃ codes, items.mapM translate = some codes := by
  induction items with
  | nil => exact ⟨[], rfl⟩
  | cons item rest ih =>
    obtain ⟨code, translated⟩ := success item (List.mem_cons_self ..)
    obtain ⟨codes, tail⟩ := ih (fun member inside => success member (List.mem_cons_of_mem _ inside))
    exact ⟨code :: codes, by simp [List.mapM_cons, translated, tail]⟩

private theorem bodyExt_some {names : List String} {f : ssa.SsaFunction} {base : Nat}
    {entry : List ssa.ValId} {link : Link} {resume : Option Edge} :
    ∀ {instrs : List ssa.SsaInstr},
      (∀ k i, instrs[k]? = some i → ∃ row,
        instrExt names f base entry i link (if k + 1 = instrs.length then resume else none) = some row) →
      ∃ rows, bodyExt names f base entry link resume instrs = some rows
  | [], _ => ⟨[], rfl⟩
  | i :: rest, rows => by
    have first : (if 0 + 1 = (i :: rest).length then resume else none) =
        (if rest.isEmpty then resume else none) := by cases rest <;> simp
    obtain ⟨row, translated⟩ := rows 0 i rfl
    rw [first] at translated
    obtain ⟨tail, later⟩ := bodyExt_some (instrs := rest) (fun k j read => by
      obtain ⟨r, run⟩ := rows (k + 1) j (by simpa using read)
      exact ⟨r, by simpa using run⟩)
    refine ⟨row :: tail, ?_⟩
    unfold bodyExt
    rw [translated, later]
    rfl

/-- A function translates when each of its instructions and terminators does. -/
theorem functionExt_of_rows {names : List String} {f : ssa.SsaFunction} {base : Nat} {link : Link}
    {entry : ssa.SsaBlock} (head : f.blocks.val.head? = some entry)
    (instrs : ∀ (row : Nat) (b : ssa.SsaBlock) (k : Nat) (i : ssa.SsaInstr),
      f.blocks.val[row]? = some b → b.instrs.val[k]? = some i →
      ∃ r, instrExt names f base entry.params.val i link (resumeAt f base entry.params.val b k) = some r)
    (terms : ∀ (row : Nat) (b : ssa.SsaBlock), f.blocks.val[row]? = some b →
      ∃ r, termBlockExt f base entry.params.val b.term link (blockPc f base row + b.instrs.val.length) =
        some r) :
    ∃ compiled, functionExt names f base link = some compiled := by
  obtain ⟨blocks, run⟩ := mapM_some_of_members (items := f.blocks.val.zipIdx)
    (translate := fun (pair : ssa.SsaBlock × Nat) =>
      blockExt names f base entry.params.val link pair.1 pair.2) (by
    intro pair member
    obtain ⟨b, row⟩ := pair
    have read : f.blocks.val[row]? = some b := List.mem_zipIdx_iff_getElem?.mp member
    obtain ⟨body, bodyRun⟩ := bodyExt_some (names := names) (f := f) (base := base)
      (entry := entry.params.val) (link := link) (resume := resumeEdge f base entry.params.val b.term)
      (instrs := b.instrs.val) (fun k i at_ => instrs row b k i read at_)
    obtain ⟨last, lastRun⟩ := terms row b read
    exact ⟨body ++ [last], by
      simp only [blockExt, bodyRun, lastRun, Option.bind_eq_bind, Option.bind_some, Option.pure_def]⟩)
  exact ⟨blocks.flatten.toArray, by
    simp only [functionExt, head, Option.bind_eq_bind, Option.bind_some, run, Option.pure_def]⟩

/-! ## Code in a linked program -/

/-- A function's translated rows and where a linked program holds them. -/
structure ExtFunctionCode (program : Program) (f : ssa.SsaFunction) (base : Nat) where
  compiled : Array Block
  entry : ssa.SsaBlock
  names : List String
  link : Link
  entryRead : f.blocks.val.head? = some entry
  lowered : functionExt names f base link = some compiled
  codeRead : ∀ offset < compiled.size,
    (program.blocks f.mod_atom.val)[base + offset]? = compiled[offset]?

def ExtFunctionCode.cfg {program : Program} {f : ssa.SsaFunction} {base : Nat}
    (code : ExtFunctionCode program f base) : FunctionCfg :=
  FunctionCfg.ofProgram program f.mod_atom.val base (base + code.compiled.size) []

private theorem ExtFunctionCode.read_at {program : Program} {f : ssa.SsaFunction} {base : Nat}
    (code : ExtFunctionCode program f base) {output : List (List Block)}
    (compiled : code.compiled = output.flatten.toArray) {row : Nat} {block : ssa.SsaBlock}
    {index : Nat} {rows : List Block} {actual : Block}
    (blockAt : f.blocks.val[row]? = some block)
    (lookup : ∀ m < rows.length, output.flatten[rowOffset f.blocks.val row + m]? = rows[m]?)
    (inside : index < rows.length) (at_ : rows[index]? = some actual) :
    (program.blocks f.mod_atom.val)[blockPc f base row + index]? = some actual := by
  have pc := rowOffset_blockPc f base row (List.getElem?_eq_some_iff.mp blockAt).1.le
  have cell := lookup index inside
  rw [at_] at cell
  have bound : rowOffset f.blocks.val row + index < code.compiled.size := by
    rw [compiled, List.size_toArray]
    exact (List.getElem?_eq_some_iff.mp cell).1
  rw [pc, Nat.add_assoc, code.codeRead _ bound, compiled, List.getElem?_toArray, cell]

/-- The row of the instruction at `index` of block `row`. -/
theorem ExtFunctionCode.instruction_at {program : Program} {f : ssa.SsaFunction} {base : Nat}
    (code : ExtFunctionCode program f base) {row index : Nat} {block : ssa.SsaBlock}
    {i : ssa.SsaInstr} (blockAt : f.blocks.val[row]? = some block)
    (at_ : block.instrs.val[index]? = some i) :
    ∃ actual, (program.blocks f.mod_atom.val)[blockPc f base row + index]? = some actual ∧
      instrExt code.names f base code.entry.params.val i code.link
        (resumeAt f base code.entry.params.val block index) = some actual := by
  obtain ⟨output, related, compiled⟩ := functionExt_run code.entryRead code.lowered
  obtain ⟨rows, rowRun, lookup⟩ := (flatten_rows related).2.1 row block blockAt
  obtain ⟨actual, rowAt, translated⟩ := (blockExt_rows rowRun).2.1 index i at_
  exact ⟨actual, code.read_at compiled blockAt lookup (List.getElem?_eq_some_iff.mp rowAt).1 rowAt,
    translated⟩

/-- The row of the terminator of block `row`. -/
theorem ExtFunctionCode.terminator_at {program : Program} {f : ssa.SsaFunction} {base : Nat}
    (code : ExtFunctionCode program f base) {row : Nat} {block : ssa.SsaBlock}
    (blockAt : f.blocks.val[row]? = some block) :
    ∃ actual, (program.blocks f.mod_atom.val)[blockPc f base row + block.instrs.val.length]? = some actual ∧
      termBlockExt f base code.entry.params.val block.term code.link
        (blockPc f base row + block.instrs.val.length) = some actual := by
  obtain ⟨output, related, compiled⟩ := functionExt_run code.entryRead code.lowered
  obtain ⟨rows, rowRun, lookup⟩ := (flatten_rows related).2.1 row block blockAt
  obtain ⟨width, -, origin⟩ := blockExt_rows rowRun
  have inside : block.instrs.val.length < rows.length := by omega
  obtain ⟨actual, rowAt⟩ : ∃ actual, rows[block.instrs.val.length]? = some actual :=
    ⟨_, List.getElem?_eq_getElem inside⟩
  refine ⟨actual, code.read_at compiled blockAt lookup inside rowAt, ?_⟩
  · rcases origin _ actual rowAt with instruction | terminator
    · obtain ⟨i, beyond, -⟩ := instruction
      simp at beyond
    · simpa using terminator.2

end BeamcProofs.Opt.Extracted.CoreToFullSsa
