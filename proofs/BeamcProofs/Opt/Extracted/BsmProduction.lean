import BeamcProofs.Opt.Extracted.BsmCandidate
import BeamcProofs.Opt.Extracted.BsmFeasibility
import BeamcProofs.Opt.Extracted.BsmEmission
import BeamcProofs.Opt.Extracted.RewriteSubst
import BeamcProofs.Opt.FullPassSound.Gvn.Substitution

namespace BeamcProofs.Opt.Extracted.Bsm

open Aeneas Aeneas.Std Result ControlFlow BeamcCore.Opt
open BeamcProofs.Ssa (add1_ok bind_eq_ok cast_usize spec_iff_ok)
open Specret (open_row read_row)
open MergeBlocks (clone_vals)

private theorem clone_incoming (es : Incoming) :
    alloc.vec.CloneVec.clone (BuiltinClone (U32 × U32)) es = ok es := by
  obtain ⟨slice, copied, same⟩ := (spec_iff_ok _ _).mp
    (Slice.clone_spec (s := es.slice) (clone := (BuiltinClone (U32 × U32)).clone) (fun _ _ => rfl))
  subst slice
  unfold alloc.vec.CloneVec.clone
  change Std.bind (Slice.clone (BuiltinClone (U32 × U32)).clone es.slice) _ = _
  rw [copied, bind_ok]

structure Hoist (before after : ssa.SsaFunction) (facts next : opt.facts.Facts) (fi h : Usize) where
  block : ssa.SsaBlock
  atHeader : before.blocks.val[h.val]? = some block
  index : Usize
  selected : opt.bsm.header_start block.instrs.deref = ok (some index)
  dsts : Specret.Values
  args : Specret.Values
  result : ssa.ValId
  parameter : ssa.ValId
  fail : ssa.BlockId
  start : block.instrs.val[index.val]? = some (.Prim dsts .BsStartMatch args (some fail))
  dst : dsts.val[0]? = some result
  arg : args.val[0]? = some parameter
  position : Usize
  sourceSlot : opt.bsm.last_parameter block.params.deref parameter = ok position
  slotPresent : position ≠ core.num.Usize.MAX
  distinct : (UScalar.cast .Usize fail) ≠ h
  failureCheck : opt.bsm.fail_region_clean before (UScalar.cast .Usize fail) h block.params.deref = ok true
  marks : Contexts
  classification : opt.bsm.ctx_values before = ok marks
  edges : Predecessors
  predecessorScan : opt.rewrite.in_edges before = ok edges
  incoming : Incoming
  atIncoming : edges.val[h.val]? = some incoming
  hasIncoming : incoming.val ≠ []
  accepted : FeasibleIncoming before h position marks incoming
  noSideEntries : ∀ (b : Nat) row, before.blocks.val[b]? = some row → NoSideExit row h
  inserted : ssa.SsaFunction
  emitted : EdgeRewrites fi fail position marks incoming before facts incoming.val.length inserted next
  insertedHeader : ssa.SsaBlock
  beforeRemoval : inserted.blocks.val[h.val]? = some insertedHeader
  trimmed : Specret.Instructions
  removed : trimmed.val =
    (insertedHeader.instrs.val.zipIdx.filter (fun (_, i) => i != index.val)).map Prod.fst
  cleared : Specret.Blocks
  clearHeader : cleared = inserted.blocks.set h { insertedHeader with instrs := alloc.vec.Vec.new ssa.SsaInstr }
  emptyHeader : ssa.SsaBlock
  reopened : cleared.val[h.val]? = some emptyHeader
  substitution : Specret.Values
  identity : opt.rewrite.identity_subst inserted.val_types.len = ok substitution
  replaceResult : substitution.val[result.val]?.isSome = true
  prepared : ssa.SsaFunction
  preparedEq : prepared = { inserted with blocks := cleared.set h { emptyHeader with instrs := trimmed } }
  rest : Slice ssa.ValId
  substituted : opt.rewrite.apply_subst prepared
    (substitution.set (UScalar.cast .Usize result) parameter).slice = ok (after, rest)

theorem hoist_one {before after : ssa.SsaFunction} {facts next : opt.facts.Facts}
    {fi h : Usize} {worked : Bool} (run : opt.bsm.hoist_one before facts fi h = ok (worked, after, next)) :
    (worked = false ∧ after = before ∧ next = facts) ∨ (worked = true ∧ Nonempty (Hoist before after facts next fi h)) := by
  unfold opt.bsm.hoist_one at run
  obtain ⟨block, atBlock, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨decision, selected, run⟩ := (bind_eq_ok _ _ _).mp run
  cases decision with
  | none =>
    cases Result.ok_injective run
    exact .inl ⟨rfl, rfl, rfl⟩
  | some idx =>
    obtain ⟨instr, instruction, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨⟨actual, atActual, dsts, args, fail, rfl, _, _⟩, _⟩ := header_start_shape selected
    have selectedAt := read_row instruction
    simp only [BeamcProofs.Ssa.deref_val] at atActual
    have same := Option.some.inj (selectedAt.symm.trans atActual)
    subst instr
    simp only [lift, bind_ok] at run
    obtain ⟨result, resultRead, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨param, paramRead, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨position, positionRead, run⟩ := (bind_eq_ok _ _ _).mp run
    split at run
    · cases Result.ok_injective run
      exact .inl ⟨rfl, rfl, rfl⟩
    · rename_i present
      split at run
      · cases Result.ok_injective run
        exact .inl ⟨rfl, rfl, rfl⟩
      · rename_i distinct
        rw [clone_vals, bind_ok] at run
        obtain ⟨clean, failure, run⟩ := (bind_eq_ok _ _ _).mp run
        cases clean <;> simp only [Bool.false_eq_true, ↓reduceIte] at run
        · cases Result.ok_injective run
          exact .inl ⟨rfl, rfl, rfl⟩
        · obtain ⟨marks, classification, run⟩ := (bind_eq_ok _ _ _).mp run
          obtain ⟨edges, predecessorScan, run⟩ := (bind_eq_ok _ _ _).mp run
          obtain ⟨group, incomingRead, run⟩ := (bind_eq_ok _ _ _).mp run
          rw [clone_incoming, bind_ok] at run
          obtain ⟨empty, emptyCheck, run⟩ := (bind_eq_ok _ _ _).mp run
          cases empty <;> simp only [Bool.false_eq_true, ↓reduceIte] at run
          · obtain ⟨allowed, incomingCheck, run⟩ := (bind_eq_ok _ _ _).mp run
            obtain ⟨possible, sideCheck, run⟩ := (bind_eq_ok _ _ _).mp run
            cases possible <;> simp only [Bool.false_eq_true, ↓reduceIte] at run
            · cases Result.ok_injective run
              exact .inl ⟨rfl, rfl, rfl⟩
            · obtain ⟨⟨id, modAtom, funAtom, arity, conv, paramTypes, retTypes, blocks, valTypes, fx⟩,
                  emission, run⟩ := (bind_eq_ok _ _ _).mp run
              let inserted : ssa.SsaFunction := ⟨id, modAtom, funAtom, arity, conv, paramTypes, retTypes, blocks, valTypes⟩
              obtain ⟨⟨row, clear⟩, atRow, run⟩ := (bind_eq_ok _ _ _).mp run
              simp only [core.mem.replace] at run
              obtain ⟨trim, removal, run⟩ := (bind_eq_ok _ _ _).mp run
              obtain ⟨⟨emptyRow, write⟩, reopened, run⟩ := (bind_eq_ok _ _ _).mp run
              obtain ⟨substTable, identity, run⟩ := (bind_eq_ok _ _ _).mp run
              obtain ⟨⟨_, set⟩, atResult, run⟩ := (bind_eq_ok _ _ _).mp run
              simp only [alloc.vec.Vec.deref_mut] at run
              obtain ⟨⟨output, rest⟩, substRun, run⟩ := (bind_eq_ok _ _ _).mp run
              cases Result.ok_injective run
              obtain ⟨allowedTrue, noSides⟩ := no_side_entries sideCheck
              obtain ⟨beforeRemoval, putClear⟩ := open_row atRow
              obtain ⟨afterClear, putTrim⟩ := open_row reopened
              obtain ⟨resultSlot, putSubst⟩ := open_row atResult
              have hasSlot : substTable.val[result.val]?.isSome = true := by
                rw [cast_usize] at resultSlot
                rw [resultSlot]
                rfl
              refine .inr ⟨rfl, ⟨{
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
                accepted := (feasible_incoming (allowedTrue ▸ incomingCheck)).2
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
              }⟩⟩
          · cases Result.ok_injective run
            exact .inl ⟨rfl, rfl, rfl⟩

theorem Hoist.substitution_slots {before after : ssa.SsaFunction} {facts next : opt.facts.Facts}
    {fi h : Usize} (edit : Hoist before after facts next fi h) :
    (edit.substitution.set (UScalar.cast .Usize edit.result) edit.parameter).val[edit.result.val]? =
      some edit.parameter ∧
    ∀ id replacement : ssa.ValId, id ≠ edit.result →
      (edit.substitution.set (UScalar.cast .Usize edit.result) edit.parameter).val[id.val]? =
        some replacement → replacement = id := by
  have inside : edit.result.val < edit.substitution.val.length := by
    have present := edit.replaceResult
    cases read : edit.substitution.val[edit.result.val]? with
    | none => simp [read] at present
    | some previous => exact (List.getElem?_eq_some_iff.mp read).1
  constructor
  · rw [alloc.vec.Vec.set_val_eq, cast_usize, List.getElem?_set_self inside]
  · intro id replacement different read
    rw [alloc.vec.Vec.set_val_eq, cast_usize, List.getElem?_set_ne
      (fun same => different (UScalar.eq_of_val_eq same.symm))] at read
    exact FullPassSound.Gvn.production_initial_alias_lookup edit.identity read

/-- Every prepared row is rewritten with the same production-resolved
table, including the terminators that transmit the new cursor. -/
theorem Hoist.substituted_rows {before after : ssa.SsaFunction} {facts next : opt.facts.Facts}
    {fi h : Usize} (edit : Hoist before after facts next fi h) {i : Nat} {row : ssa.SsaBlock}
    (placed : edit.prepared.blocks.val[i]? = some row) :
    ∃ final, after.blocks.val[i]? = some final ∧ RewriteSubst.Block edit.rest row final :=
  (RewriteSubst.apply_subst_rows edit.substituted).2.2.2 i row placed

end BeamcProofs.Opt.Extracted.Bsm
