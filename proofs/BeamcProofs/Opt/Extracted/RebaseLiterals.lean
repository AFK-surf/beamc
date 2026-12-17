import BeamcProofs.Opt.EscapeCommon
import BeamcProofs.Opt.Extracted.CoreToFullSsa

namespace BeamcProofs.Opt.Extracted.RebaseLiterals

open Aeneas Aeneas.Std Result ControlFlow
open BeamcCore.Opt
open BeamcProofs.Opt.Escape (vidx_mut_ok)
open BeamcProofs.Ssa (add1_ok bind_eq_ok loop_ind)
open Spec FullMachine

/-- The relocation changes only a constant's arena index. Arithmetic is stated
on natural numbers because a successful extracted addition has no overflow. -/
def RebasedInstr (base delta : U32) (before after : ssa.SsaInstr) : Prop :=
  match before with
  | .ConstLiteral dst lit =>
    ∃ shifted, after = .ConstLiteral dst shifted ∧
      shifted.val = if lit.val < base.val then lit.val else lit.val + delta.val
  | _ => after = before

def RebasedBlock (base delta : U32) (before after : ssa.SsaBlock) : Prop :=
  after = { before with instrs := after.instrs } ∧
    after.instrs.val.length = before.instrs.val.length ∧
    ∀ (j : Nat) instr, before.instrs.val[j]? = some instr →
      ∃ updated, after.instrs.val[j]? = some updated ∧ RebasedInstr base delta instr updated

def PrefixRel {α : Type} (rel : α → α → Prop) (source current : List α)
    (cursor : Nat) : Prop :=
  cursor ≤ source.length ∧ current.length = source.length ∧
    (∀ j, cursor ≤ j → current[j]? = source[j]?) ∧
    ∀ j, j < cursor → ∀ item, source[j]? = some item →
      ∃ updated, current[j]? = some updated ∧ rel item updated

theorem prefix_start {α : Type} (rel : α → α → Prop) (source : List α) :
    PrefixRel rel source source 0 := by
  simp [PrefixRel]

theorem prefix_set {α : Type} {rel : α → α → Prop} {source current : List α}
    {cursor : Nat} {old new : α} (inv : PrefixRel rel source current cursor)
    (inside : cursor < current.length) (read : current[cursor]? = some old)
    (relocated : rel old new) : PrefixRel rel source (current.set cursor new) (cursor + 1) := by
  obtain ⟨cursorBound, sameLength, unread, prior⟩ := inv
  refine ⟨by omega, by simpa using sameLength, ?_, ?_⟩
  · intro j hj
    rw [List.getElem?_set_ne (by omega : cursor ≠ j)]
    exact unread j (by omega)
  · intro j hj item atSource
    by_cases earlier : j < cursor
    · obtain ⟨previous, atCurrent, same⟩ := prior j earlier item atSource
      exact ⟨previous, by simpa only [List.getElem?_set_ne (by omega : cursor ≠ j)]
        using atCurrent, same⟩
    · have eq : j = cursor := by omega
      subst j
      have same : old = item := Option.some.inj
        (read.symm.trans ((unread cursor (Nat.le_refl _)).trans atSource))
      subst item
      exact ⟨new, List.getElem?_set_self inside, relocated⟩

private abbrev Instrs := alloc.vec.Vec ssa.SsaInstr

private theorem relocate_instrs {base delta : U32} {source out : Instrs}
    (run : ssa.program.rebase_literals_loop0_loop0 base delta source 0#usize = ok out) :
    out.val.length = source.val.length ∧
      ∀ (j : Nat) instr, source.val[j]? = some instr →
        ∃ updated, out.val[j]? = some updated ∧ RebasedInstr base delta instr updated := by
  unfold ssa.program.rebase_literals_loop0_loop0 at run
  suffices complete : PrefixRel (RebasedInstr base delta) source.val out.val source.val.length by
    exact ⟨complete.2.1, fun j instr read =>
      complete.2.2.2 j (List.getElem?_eq_some_iff.mp read).1 instr read⟩
  refine loop_ind _ (fun (instrs, i) => source.val.length - i.val)
    (fun (instrs, i) => PrefixRel (RebasedInstr base delta) source.val instrs.val i.val)
    (fun result => PrefixRel (RebasedInstr base delta) source.val result.val source.val.length)
    ?_ _ _ (prefix_start _ _) run
  rintro ⟨instrs, i⟩ inv
  constructor
  · intro result step
    simp only [ssa.program.rebase_literals_loop0_loop0.body] at step
    split at step
    · simp [bind_eq_ok] at step
    · rename_i pastEnd
      have past : instrs.val.length ≤ i.val := by simpa using pastEnd
      have done : i.val = source.val.length := by
        have := inv.1
        have := inv.2.1
        omega
      have eq : instrs = result := by simpa using step
      subst result
      exact done ▸ inv
  · intro next step
    simp only [ssa.program.rebase_literals_loop0_loop0.body] at step
    split at step
    · rw [bind_eq_ok] at step
      obtain ⟨⟨current, put⟩, read, step⟩ := step
      obtain ⟨inside, atCursor, rfl⟩ := vidx_mut_ok _ _ _ _ read
      change Std.bind _ _ = ok (cont next) at step
      rw [bind_eq_ok] at step
      obtain ⟨updated, shifted, step⟩ := step
      rw [bind_eq_ok] at step
      obtain ⟨i', advance, step⟩ := step
      have moved : RebasedInstr base delta current updated := by
        cases current <;> try exact (Result.ok_injective shifted).symm
        case ConstLiteral dst lit =>
          rw [bind_eq_ok] at shifted
          obtain ⟨ident, added, outEq⟩ := shifted
          refine ⟨ident, (Result.ok_injective outEq).symm, ?_⟩
          split at added
          · rename_i atOrAbove
            have above : base.val ≤ lit.val := by simpa using atOrAbove
            have exactAdd := UScalar.add_equiv lit delta
            rw [added] at exactAdd
            simp at exactAdd
            simpa [Nat.not_lt.mpr above] using exactAdd.2.1
          · rename_i below
            have belowVal : lit.val < base.val := by simpa using below
            have eq := Result.ok_injective added
            simp [← eq, belowVal]
      simp at step
      subst next
      have iVal := add1_ok _ _ advance
      have readSome : instrs.val[i.val]? = some current := by
        simp [List.getElem?_eq_getElem inside, atCursor]
      refine ⟨?_, by have := inv.1; have := inv.2.1; simp only; omega⟩
      simpa only [alloc.vec.Vec.set_val_eq, iVal] using prefix_set inv inside readSome moved
    · simp at step

private theorem rebase_zero (base : U32) (instr : ssa.SsaInstr) :
    RebasedInstr base 0#u32 instr instr := by
  cases instr <;> simp [RebasedInstr]

private def functionState (f : ssa.SsaFunction) :=
  (f.id, f.mod_atom, f.fun_atom, f.arity, f.conv, f.param_types, f.ret_types,
    f.blocks, f.val_types)

private theorem relocate_blocks {base delta : U32} {source : ssa.SsaFunction} {result}
    (run : ssa.program.rebase_literals_loop0 source base delta 0#usize = ok result) :
    ∃ out : ssa.SsaFunction, functionState out = result ∧
      out = { source with blocks := out.blocks } ∧
      PrefixRel (RebasedBlock base delta) source.blocks.val out.blocks.val source.blocks.val.length := by
  unfold ssa.program.rebase_literals_loop0 at run
  let shape (f : ssa.SsaFunction) := f = { source with blocks := f.blocks }
  refine loop_ind _ (fun (_, i) => source.blocks.val.length - i.val)
    (fun (f, i) => shape f ∧
      PrefixRel (RebasedBlock base delta) source.blocks.val f.blocks.val i.val)
    (fun state => ∃ out : ssa.SsaFunction, functionState out = state ∧ shape out ∧
      PrefixRel (RebasedBlock base delta) source.blocks.val out.blocks.val source.blocks.val.length)
    ?_ _ _ ⟨by cases source; rfl, prefix_start _ _⟩ run
  rintro ⟨f, i⟩ ⟨layout, inv⟩
  constructor
  · intro result step
    simp only [ssa.program.rebase_literals_loop0.body] at step
    split at step
    · simp [bind_eq_ok] at step
    · rename_i pastEnd
      have past : f.blocks.val.length ≤ i.val := by simpa using pastEnd
      have done : i.val = source.blocks.val.length := by
        have := inv.1
        have := inv.2.1
        omega
      have eq : functionState f = result := by simpa [functionState] using step
      exact ⟨f, eq, layout, done ▸ inv⟩
  · intro next step
    simp only [ssa.program.rebase_literals_loop0.body] at step
    split at step
    · rw [bind_eq_ok] at step
      obtain ⟨⟨current, put⟩, read, step⟩ := step
      obtain ⟨inside, atCursor, rfl⟩ := vidx_mut_ok _ _ _ _ read
      change Std.bind _ _ = ok (cont next) at step
      rw [bind_eq_ok] at step
      obtain ⟨instrs, moved, step⟩ := step
      rw [bind_eq_ok] at step
      obtain ⟨i', advance, step⟩ := step
      simp at step
      subst next
      have iVal := add1_ok _ _ advance
      have readSome : f.blocks.val[i.val]? = some current := by
        simp [List.getElem?_eq_getElem inside, atCursor]
      have related : RebasedBlock base delta current { current with instrs } :=
        ⟨rfl, relocate_instrs moved⟩
      refine ⟨⟨?_, ?_⟩, by have := inv.1; have := inv.2.1; simp only; omega⟩
      · exact congrArg (fun prior =>
          { prior with blocks := f.blocks.set i { current with instrs } }) layout
      · simpa only [alloc.vec.Vec.set_val_eq, iVal] using prefix_set inv inside readSome related
    · simp at step

/-- The production function preserves the function and block layouts and
relocates each instruction in place. -/
theorem rebase_literals_spec {base delta : U32} {source out : ssa.SsaFunction}
    (run : ssa.program.rebase_literals source base delta = ok out) :
    out = { source with blocks := out.blocks } ∧
      out.blocks.val.length = source.blocks.val.length ∧
      ∀ (j : Nat) b, source.blocks.val[j]? = some b →
        ∃ updated, out.blocks.val[j]? = some updated ∧ RebasedBlock base delta b updated := by
  unfold ssa.program.rebase_literals at run
  split at run
  · rename_i zero
    subst delta
    cases Result.ok_injective run
    refine ⟨by cases source; rfl, rfl, ?_⟩
    intro j b read
    refine ⟨b, read, by cases b; rfl, rfl, ?_⟩
    intro k instr atInstr
    exact ⟨instr, atInstr, rebase_zero base instr⟩
  · rw [bind_eq_ok] at run
    obtain ⟨state, loopRun, rebuilt⟩ := run
    obtain ⟨f, rfl, shape, complete⟩ := relocate_blocks loopRun
    have eq : f = out := by
      cases f
      exact Result.ok_injective rebuilt
    subst out
    exact ⟨shape, complete.2.1, fun j b read =>
      complete.2.2.2 j (List.getElem?_eq_some_iff.mp read).1 b read⟩

/-- An actual literal instruction stays at the same program position and
keeps its destination. Its index is unchanged below the prepared boundary
and moves by the append offset at or above it. -/
theorem rebase_literals_index {base delta lit : U32} {source out : ssa.SsaFunction}
    {b : ssa.SsaBlock} {blockIndex instrIndex : Nat} {dst : ssa.ValId}
    (run : ssa.program.rebase_literals source base delta = ok out)
    (atBlock : source.blocks.val[blockIndex]? = some b)
    (atInstr : b.instrs.val[instrIndex]? = some (.ConstLiteral dst lit)) :
    ∃ updated shifted, out.blocks.val[blockIndex]? = some updated ∧
      updated.instrs.val[instrIndex]? = some (.ConstLiteral dst shifted) ∧
      shifted.val = if lit.val < base.val then lit.val else lit.val + delta.val := by
  obtain ⟨updated, read, related⟩ := (rebase_literals_spec run).2.2 _ _ atBlock
  obtain ⟨instr, readInstr, moved⟩ := related.2.2 _ _ atInstr
  obtain ⟨shifted, rfl, indexEq⟩ := moved
  exact ⟨updated, shifted, read, readInstr, indexEq⟩

private theorem fold_push_keeps_slot {α β : Type} (nodes : List α)
    (encode : Array β → α → β) (values : Array β) (j : Nat) (inside : j < values.size) :
    (nodes.foldl (fun acc node => acc.push (encode acc node)) values)[j]? = values[j]? := by
  induction nodes generalizing values with
  | nil => rfl
  | cons node rest ih =>
    simp only [List.foldl_cons]
    have next : j < (values.push (encode values node)).size := by
      rw [Array.size_push]
      omega
    rw [ih _ next]
    rw [Array.getElem?_eq_getElem inside]
    exact Array.getElem?_push_lt inside

/-- The FullSSA lookup for an existing slot is unaffected by later nodes. -/
theorem literalTable_append {before after : ssa.SsaProgram} {extra : List ssa.LitNode} {j : Nat}
    (pool : after.literals.val = before.literals.val ++ extra)
    (records : after.records = before.records)
    (inside : j < before.literals.val.length) :
    (CoreToFullSsa.literalTable after)[j]? = (CoreToFullSsa.literalTable before)[j]? := by
  have inTable : j < (CoreToFullSsa.literalTable before).size := by
    rwa [CoreToFullSsa.literalTable_size]
  unfold CoreToFullSsa.literalTable at inTable ⊢
  rw [pool, records, List.foldl_append]
  exact fold_push_keeps_slot extra _ _ j inTable

/-- A prepared literal retains both its Rust index and the FullSSA value
resolved at that index after appending function-local literals. -/
theorem rebase_prepared_literal {base delta lit : U32}
    {source out : ssa.SsaFunction} {b : ssa.SsaBlock} {blockIndex instrIndex : Nat}
    {dst : ssa.ValId} {prepared final : ssa.SsaProgram} {extra : List ssa.LitNode}
    (run : ssa.program.rebase_literals source base delta = ok out)
    (atBlock : source.blocks.val[blockIndex]? = some b)
    (atInstr : b.instrs.val[instrIndex]? = some (.ConstLiteral dst lit))
    (below : lit.val < base.val) (boundary : base.val = prepared.literals.val.length)
    (pool : final.literals.val = prepared.literals.val ++ extra)
    (records : final.records = prepared.records) :
    (∃ updated, out.blocks.val[blockIndex]? = some updated ∧
      updated.instrs.val[instrIndex]? = some (.ConstLiteral dst lit)) ∧
      (CoreToFullSsa.programLink (funIndex := none) final).literal lit.val =
        (CoreToFullSsa.programLink (funIndex := none) prepared).literal lit.val := by
  obtain ⟨updated, shifted, atUpdated, atRelocated, exactIndex⟩ :=
    rebase_literals_index run atBlock atInstr
  have sameVal : shifted.val = lit.val := by simpa [below] using exactIndex
  have same : shifted = lit := UScalar.eq_of_val_eq sameVal
  subst shifted
  refine ⟨⟨updated, atUpdated, atRelocated⟩, ?_⟩
  exact congrArg Option.join (literalTable_append pool records (boundary ▸ below))

/-- For a function-local literal, the preceding functions contribute the
append offset. The shifted slot selects the function's own node and its
FullSSA lookup is stable as subsequent functions append their nodes. -/
theorem rebase_own_literal {base delta lit : U32}
    {source out : ssa.SsaFunction} {b : ssa.SsaBlock} {blockIndex instrIndex : Nat}
    {dst : ssa.ValId} {assembled final : ssa.SsaProgram} {node : ssa.LitNode}
    {prepared prior own later : List ssa.LitNode}
    (run : ssa.program.rebase_literals source base delta = ok out)
    (atBlock : source.blocks.val[blockIndex]? = some b)
    (atInstr : b.instrs.val[instrIndex]? = some (.ConstLiteral dst lit))
    (ownIndex : base.val ≤ lit.val)
    (boundary : base.val = prepared.length) (offset : delta.val = prior.length)
    (atOwned : own[lit.val - base.val]? = some node)
    (pool : assembled.literals.val = (prepared ++ prior) ++ own)
    (finalPool : final.literals.val = assembled.literals.val ++ later)
    (records : final.records = assembled.records) :
    ∃ updated shifted, out.blocks.val[blockIndex]? = some updated ∧
      updated.instrs.val[instrIndex]? = some (.ConstLiteral dst shifted) ∧
      shifted.val = lit.val + prior.length ∧ assembled.literals.val[shifted.val]? = some node ∧
      (CoreToFullSsa.programLink (funIndex := none) final).literal shifted.val =
        (CoreToFullSsa.programLink (funIndex := none) assembled).literal shifted.val := by
  obtain ⟨updated, shifted, atUpdated, atRelocated, exactIndex⟩ :=
    rebase_literals_index run atBlock atInstr
  have shiftedByPrior : shifted.val = lit.val + prior.length := by
    simpa [Nat.not_lt.mpr ownIndex, offset] using exactIndex
  have afterPrefix : (prepared ++ prior).length ≤ shifted.val := by
    simp only [List.length_append]
    omega
  have targetIndex : shifted.val - (prepared ++ prior).length = lit.val - base.val := by
    simp only [List.length_append]
    omega
  have atNode : assembled.literals.val[shifted.val]? = some node := by
    rwa [pool, List.getElem?_append_right afterPrefix, targetIndex]
  refine ⟨updated, shifted, atUpdated, atRelocated, shiftedByPrior, atNode, ?_⟩
  exact congrArg Option.join (literalTable_append finalPool records
    (List.getElem?_eq_some_iff.mp atNode).1)

private theorem literal_step (runtime : Runtime World) (code : FullSsa.Program)
    (state : State World) {program : ssa.SsaProgram} {f : ssa.SsaFunction}
    {base : Nat} {entry : List ssa.ValId} {dst : ssa.ValId} {lit : U32} {value : FullVal}
    (typed : f.val_types.val[dst.val]? = some .Term)
    (resolved : (CoreToFullSsa.programLink (funIndex := none) program).literal lit.val = some value)
    (placed : (code.blocks state.currentModule)[state.frame.point.pc]? =
      CoreToFullSsa.instr f base entry (.ConstLiteral dst lit) (CoreToFullSsa.programLink (funIndex := none) program)) :
    FullSsa.step runtime code state =
      .next [] (state.advance.withRegs (state.frame.regs.write (CoreToFullSsa.slot entry dst) value)) := by
  have bodyEq : CoreToFullSsa.instr f base entry (.ConstLiteral dst lit)
      (CoreToFullSsa.programLink (funIndex := none) program) =
        some (.prim ⟨.move, [.constant value], [CoreToFullSsa.slot entry dst], none⟩) := by
    change (do
        let .Term ← f.val_types.val[dst.val]? | none
        let literal ← (CoreToFullSsa.programLink (funIndex := none) program).literal lit.val
        pure (FullSsa.Block.prim ⟨.move, [.constant literal], [CoreToFullSsa.slot entry dst], none⟩)) = _
    simp [typed, resolved]
  obtain ⟨observed, decoded, step⟩ := CoreToFullSsa.step_literal runtime code state bodyEq placed
  have observedEq : some observed = some value := by
    calc
      some observed = (CoreToFullSsa.programLink (funIndex := none) program).literal lit.val := by
        simp [CoreToFullSsa.programLink, decoded]
      _ = some value := resolved
  exact Option.some.inj observedEq ▸ step

/-- Constants from the already prepared cross-module arena execute identically
before and after appending new function literals and rebasing the function. -/
theorem rebase_prepared_literal_steps (runtime : Runtime World)
    (before after : FullSsa.Program) (state : State World) {base delta lit : U32}
    {source out : ssa.SsaFunction} {b : ssa.SsaBlock} {blockIndex instrIndex pcBase : Nat}
    {entry : List ssa.ValId} {dst : ssa.ValId}
    {prepared final : ssa.SsaProgram} {extra : List ssa.LitNode} {value : FullVal}
    (run : ssa.program.rebase_literals source base delta = ok out)
    (atBlock : source.blocks.val[blockIndex]? = some b)
    (atInstr : b.instrs.val[instrIndex]? = some (.ConstLiteral dst lit))
    (below : lit.val < base.val) (boundary : base.val = prepared.literals.val.length)
    (pool : final.literals.val = prepared.literals.val ++ extra)
    (records : final.records = prepared.records)
    (resolved : (CoreToFullSsa.programLink (funIndex := none) prepared).literal lit.val = some value)
    (typed : source.val_types.val[dst.val]? = some .Term)
    (beforeCode : (before.blocks state.currentModule)[state.frame.point.pc]? =
      CoreToFullSsa.instr source pcBase entry (.ConstLiteral dst lit)
        (CoreToFullSsa.programLink (funIndex := none) prepared))
    (afterCode : (after.blocks state.currentModule)[state.frame.point.pc]? =
      CoreToFullSsa.instr out pcBase entry (.ConstLiteral dst lit) (CoreToFullSsa.programLink (funIndex := none) final)) :
    (∃ updated, out.blocks.val[blockIndex]? = some updated ∧
      updated.instrs.val[instrIndex]? = some (.ConstLiteral dst lit)) ∧
    FullSsa.step runtime after state = FullSsa.step runtime before state := by
  obtain ⟨relocated, lookup⟩ := rebase_prepared_literal run atBlock atInstr below boundary pool records
  have typedOut : out.val_types.val[dst.val]? = some .Term := by
    rwa [(rebase_literals_spec run).1]
  have resolvedFinal : (CoreToFullSsa.programLink (funIndex := none) final).literal lit.val = some value := lookup.trans resolved
  exact ⟨relocated, (literal_step runtime after state typedOut resolvedFinal afterCode).trans
    (literal_step runtime before state typed resolved beforeCode).symm⟩

/-- Relocating a function-local literal selects the same decoded value in
the assembled prefix and in the final arena. The relocated instruction's
actual FullSSA step writes that value to the original destination slot. -/
theorem rebase_own_literal_step (runtime : Runtime World) (code : FullSsa.Program)
    (state : State World) {base delta lit : U32}
    {source out : ssa.SsaFunction} {b : ssa.SsaBlock} {blockIndex instrIndex pcBase : Nat}
    {entry : List ssa.ValId} {dst : ssa.ValId}
    {assembled final : ssa.SsaProgram} {node : ssa.LitNode} {value : FullVal}
    {prepared prior own later : List ssa.LitNode}
    (run : ssa.program.rebase_literals source base delta = ok out)
    (atBlock : source.blocks.val[blockIndex]? = some b)
    (atInstr : b.instrs.val[instrIndex]? = some (.ConstLiteral dst lit))
    (ownIndex : base.val ≤ lit.val)
    (boundary : base.val = prepared.length) (offset : delta.val = prior.length)
    (atOwned : own[lit.val - base.val]? = some node)
    (pool : assembled.literals.val = (prepared ++ prior) ++ own)
    (finalPool : final.literals.val = assembled.literals.val ++ later)
    (records : final.records = assembled.records)
    (resolved : (CoreToFullSsa.programLink (funIndex := none) assembled).literal (lit.val + prior.length) = some value)
    (typed : source.val_types.val[dst.val]? = some .Term)
    (placed : ∀ shifted, shifted.val = lit.val + prior.length →
      (code.blocks state.currentModule)[state.frame.point.pc]? =
        CoreToFullSsa.instr out pcBase entry (.ConstLiteral dst shifted)
          (CoreToFullSsa.programLink (funIndex := none) final)) :
    ∃ updated shifted, out.blocks.val[blockIndex]? = some updated ∧
      updated.instrs.val[instrIndex]? = some (.ConstLiteral dst shifted) ∧
      shifted.val = lit.val + prior.length ∧ assembled.literals.val[shifted.val]? = some node ∧
      FullSsa.step runtime code state =
        .next [] (state.advance.withRegs (state.frame.regs.write (CoreToFullSsa.slot entry dst) value)) := by
  obtain ⟨updated, shifted, readBlock, readInstr, shiftedIndex, readNode, lookup⟩ :=
    rebase_own_literal run atBlock atInstr ownIndex boundary offset atOwned pool finalPool records
  have typedOut : out.val_types.val[dst.val]? = some .Term := by
    rw [(rebase_literals_spec run).1]
    exact typed
  have resolvedFinal : (CoreToFullSsa.programLink (funIndex := none) final).literal shifted.val = some value := by
    rw [lookup, shiftedIndex]
    exact resolved
  exact ⟨updated, shifted, readBlock, readInstr, shiftedIndex, readNode,
    literal_step runtime code state typedOut resolvedFinal (placed shifted shiftedIndex)⟩

end BeamcProofs.Opt.Extracted.RebaseLiterals
