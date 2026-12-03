import BeamcProofs.Opt.Extracted.UnboxScalarFloat

namespace BeamcProofs.Opt.Extracted.UnboxScalar

open Lean Aeneas Aeneas.Std Result ControlFlow BeamcCore.Opt
open BeamcProofs.Spec FullMachine FullSsa
open BeamcProofs.Ssa (bind_eq_ok)
open Specret (Functions read_row)

local macro "bridge " field:ident : term =>
  pure (mkIdent (mkPrivateNameCore `BeamcProofs.Opt.Extracted.CoreToFullSsa
    (`BeamcProofs.Opt.Extracted.CoreToFullSsa ++ field.getId)))

local macro "unfold_bridge " field:ident : tactic =>
  let actual := mkIdent (mkPrivateNameCore `BeamcProofs.Opt.Extracted.CoreToFullSsa
    (`BeamcProofs.Opt.Extracted.CoreToFullSsa ++ field.getId))
  `(tactic| unfold $actual:ident)

private theorem mapped_member {α β : Type} (encode : α → Option β)
    {rows : List α} {output : List β} (run : rows.mapM encode = some output)
    {row : α} (member : row ∈ rows) : ∃ word, encode row = some word := by
  induction rows generalizing output with
  | nil => simp at member
  | cons first tail ih =>
    cases head : encode first with
    | none => simp [List.mapM_cons, head] at run
    | some word =>
      cases rest : tail.mapM encode with
      | none => simp [List.mapM_cons, head, rest] at run
      | some tailWords =>
        rcases List.mem_cons.mp member with same | later
        · subst row
          exact ⟨word, head⟩
        · exact ih rest later

/-- The module-local translation includes every function from the original
function arena and every instruction of each of its blocks. -/
theorem projected_instruction {p : ssa.SsaProgram} {external : Exports} {program : Program}
    (built : CoreToFullSsa.program p external = some program)
    {f : ssa.SsaFunction} (function : f ∈ p.functions.val)
    {b : ssa.SsaBlock} (block : b ∈ f.blocks.val)
    {i : ssa.SsaInstr} (instr : i ∈ b.instrs.val) :
    ∃ base entry projected, CoreToFullSsa.instr f base entry i (CoreToFullSsa.programLink p) = some projected := by
  let modules := (p.functions.val.map (·.mod_atom.val)).eraseDups
  have member : f.mod_atom.val ∈ modules := by
    simp only [modules, List.mem_eraseDups]
    exact List.mem_map.mpr ⟨f, function, rfl⟩
  cases encoded : modules.mapM ((bridge moduleCode) p (CoreToFullSsa.programLink p)) with
  | none =>
    unfold CoreToFullSsa.program at built
    change (do let rows ← modules.mapM ((bridge moduleCode) p (CoreToFullSsa.programLink p)); some _) = _ at built
    rw [encoded] at built
    cases built
  | some output =>
    obtain ⟨_, moduleRun⟩ := mapped_member _ encoded member
    let layout := (bridge moduleLayout) p f.mod_atom.val
    have filtered : f ∈ p.functions.val.filter (fun g => g.mod_atom.val == f.mod_atom.val) :=
      List.mem_filter.mpr ⟨function, by simp⟩
    obtain ⟨base, placed⟩ := (bridge placeFunctions_contains) _ 0 filtered
    let encode := fun (row : ssa.SsaFunction × Nat) =>
      CoreToFullSsa.function row.1 row.2 (fun _ => none) (CoreToFullSsa.programLink p)
    change (do let words ← layout.mapM encode; some _) = _ at moduleRun
    cases words : layout.mapM encode with
    | none => rw [words] at moduleRun; cases moduleRun
    | some _ =>
      obtain ⟨_, functionRun⟩ := mapped_member encode words (show (f, base) ∈ layout from placed)
      change CoreToFullSsa.function f base (fun _ => none) (CoreToFullSsa.programLink p) = _ at functionRun
      unfold CoreToFullSsa.function at functionRun
      cases entryRead : f.blocks.val.head? with
      | none => rw [entryRead] at functionRun; cases functionRun
      | some entry =>
        rw [entryRead] at functionRun
        let translate := fun row => CoreToFullSsa.block f base entry.params.val (fun _ => none) row
          (CoreToFullSsa.programLink p)
        change (do let words ← f.blocks.val.mapM translate; some words.flatten.toArray) = _ at functionRun
        cases blocks : f.blocks.val.mapM translate with
        | none => rw [blocks] at functionRun; cases functionRun
        | some _ =>
          obtain ⟨_, blockRun⟩ := mapped_member translate blocks block
          change CoreToFullSsa.block f base entry.params.val (fun _ => none) b (CoreToFullSsa.programLink p) = _ at blockRun
          unfold CoreToFullSsa.block at blockRun
          let translateInstr := fun row => CoreToFullSsa.instr f base entry.params.val row (CoreToFullSsa.programLink p)
          change (do
            let body ← b.instrs.val.mapM translateInstr
            let last ← CoreToFullSsa.term f base entry.params.val (fun _ => none) b.term
              (CoreToFullSsa.programLink p)
            some (body ++ [Block.control last])) = _ at blockRun
          cases instructions : b.instrs.val.mapM translateInstr with
          | none => rw [instructions] at blockRun; cases blockRun
          | some _ =>
            obtain ⟨word, found⟩ := mapped_member translateInstr instructions instr
            exact ⟨base, entry.params.val, word, found⟩

private def finderBody {α : Type} (selector : ssa.SsaInstr → Result (Option α))
    (functions : Functions) (fi b : Usize) (state : Bool × Usize) :
    Result (ControlFlow (Bool × Usize) Bool) := do
  let (found, k) := state
  let f ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ssa.SsaFunction) functions fi
  let row ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ssa.SsaBlock) f.blocks b
  if k < row.instrs.len then
    let row' ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ssa.SsaBlock) f.blocks b
    let instr ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ssa.SsaInstr) row'.instrs k
    let candidate ← selector instr
    let selected ← if core.option.Option.is_some candidate then ok true else ok found
    let next ← k + 1#usize
    ok (cont (selected, next))
  else ok (done found)

private theorem unsupported_search {α : Type} {selector : ssa.SsaInstr → Result (Option α)}
    {functions : Functions} {fi b : Usize}
    (excluded : ∀ f row i chosen, f ∈ functions.val → row ∈ f.blocks.val → i ∈ row.instrs.val →
      selector i ≠ ok (some chosen)) :
    loop (finderBody selector functions fi b) (false, 0#usize) ≠ ok true := by
  intro run
  have impossible := loop_partial (finderBody selector functions fi b)
    (fun state => state.1 = false) (fun result => result = false) ?_ _ rfl _ run
  · cases impossible
  · rintro ⟨found, k⟩ prior
    change found = false at prior
    subst found
    constructor
    · intro result stop
      simp only [finderBody] at stop
      obtain ⟨f, read, stop⟩ := (bind_eq_ok _ _ _).mp stop
      obtain ⟨row, opened, stop⟩ := (bind_eq_ok _ _ _).mp stop
      split at stop
      · simp [bind_eq_ok] at stop
      · exact (ControlFlow.done.inj (Result.ok_injective stop)).symm
    · rintro ⟨found, next⟩ step
      simp only [finderBody] at step
      obtain ⟨f, read, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨row, opened, step⟩ := (bind_eq_ok _ _ _).mp step
      split at step
      · obtain ⟨row', opened', step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨instr, loaded, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨candidate, tested, step⟩ := (bind_eq_ok _ _ _).mp step
        cases candidate with
        | none =>
          simp only [core.option.Option.is_some, Option.isSome, Bool.false_eq_true, ↓reduceIte, bind_ok] at step
          obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
          cases Result.ok_injective step
          rfl
        | some result =>
          exact False.elim (excluded f row' instr result (List.mem_of_getElem? (read_row read))
            (List.mem_of_getElem? (read_row opened')) (List.mem_of_getElem? (read_row loaded)) tested)
      · cases Result.ok_injective step

theorem no_sqrt_of_projection {p : ssa.SsaProgram} {fi : Usize} {facts : opt.facts.Facts}
    {external : Exports} {program : Program} (built : CoreToFullSsa.program p external = some program) :
    NoSqrt p fi facts := by
  intro f cf _ _ b _
  change loop (finderBody (fun i => opt.unbox.sqrt_operand i cf facts fi) p.functions fi b)
    (false, 0#usize) ≠ ok true
  apply unsupported_search
  intro fn row instruction candidate hasFunction hasBlock hasInstruction selected
  obtain ⟨_, _, _, projected⟩ := projected_instruction built hasFunction hasBlock hasInstruction
  cases instruction <;> try solve | cases Result.ok_injective selected
  case Prim _ op _ _ =>
    cases op <;> try solve | cases Result.ok_injective selected
    simp [CoreToFullSsa.instr, CoreToFullSsa.prim] at projected

theorem no_trunc_of_projection {p : ssa.SsaProgram} {fi : Usize} {facts : opt.facts.Facts}
    {external : Exports} {program : Program} (built : CoreToFullSsa.program p external = some program) :
    NoTrunc p fi facts := by
  intro f cf _ _ b _
  change loop (finderBody (fun i => opt.unbox.trunc_operand i cf facts fi) p.functions fi b)
    (false, 0#usize) ≠ ok true
  apply unsupported_search
  intro fn row instruction candidate hasFunction hasBlock hasInstruction selected
  obtain ⟨_, _, _, projected⟩ := projected_instruction built hasFunction hasBlock hasInstruction
  cases instruction <;> try solve | cases Result.ok_injective selected
  case Prim _ op _ _ =>
    cases op <;> try solve | cases Result.ok_injective selected
    simp [CoreToFullSsa.instr, CoreToFullSsa.prim] at projected

theorem no_comparison_of_projection {p : ssa.SsaProgram} {fi : Usize} {facts : opt.facts.Facts}
    {external : Exports} {program : Program} (built : CoreToFullSsa.program p external = some program) :
    NoComparison p fi facts := by
  intro f kinds cf _ _ b _
  change loop (finderBody (fun i => opt.unbox.float_cmp_operands i kinds.deref cf facts fi) p.functions fi b)
    (false, 0#usize) ≠ ok true
  apply unsupported_search
  rintro fn row instruction ⟨op, left, right, dst⟩ hasFunction hasBlock hasInstruction selected
  obtain ⟨_, _, _, projected⟩ := projected_instruction built hasFunction hasBlock hasInstruction
  obtain ⟨candidate⟩ := Unbox.comparison_candidate selected
  rw [candidate.row] at projected
  simp [CoreToFullSsa.instr, CoreToFullSsa.prim] at projected

end BeamcProofs.Opt.Extracted.UnboxScalar
