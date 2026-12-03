import BeamcProofs.Opt.FullPassSound.Fold.PeepholeFloat
import BeamcProofs.Opt.FullPassSound.Fold.PeepholeProjections

namespace BeamcProofs.Opt.FullPassSound.Fold

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open Spec FullMachine FullSsa Extracted Gvn
open BeamcProofs.Ssa (bind_eq_ok)

open Lean Elab Term in
local elab "floatOrigin%" : term => do
  let mod := `BeamcProofs.Opt.FullPassSound.Fold.PeepholeFloat
  let ns := `BeamcProofs.Opt.FullPassSound.Fold.FloatConversion
  Lean.mkConstWithLevelParams (Lean.mkPrivateNameCore mod (ns.append `origin))

/-- Production alias assignments use an origin of the substituted operand
or the one-step substitution of a recorded constructor field. -/
inductive PeepholeAliasOriginAt (state : opt.fold.PeepholeState) (dst representative : ssa.ValId) :
    ssa.SsaInstr → Prop where
  | box {src used} :
      opt.ir.r src state.subst.deref = ok used →
      opt.fold.origin state.origins.deref used = ok (.Unboxed representative) →
      PeepholeAliasOriginAt state dst representative (.BoxI64 dst src)
  | unbox {src used fail} :
      opt.ir.r src state.subst.deref = ok used →
      opt.fold.origin state.origins.deref used = ok (.Boxed representative) →
      PeepholeAliasOriginAt state dst representative (.UnboxI64 dst src fail)
  | float {conversion : FloatConversion} {dsts args rewritten : alloc.vec.Vec ssa.ValId} {fail : Option ssa.BlockId}
      {used : ssa.ValId} :
      dsts.val = [dst] →
      opt.ir.instr_subst_uses (.Prim dsts conversion.opcode args fail) state.subst.deref =
        ok (.Prim dsts conversion.opcode rewritten fail) →
      rewritten.val = [used] →
      opt.fold.origin state.origins.deref used = ok (floatOrigin% conversion representative) →
      PeepholeAliasOriginAt state dst representative (.Prim dsts conversion.opcode args fail)
  | projection {kind : Projection} {src used field : ssa.ValId} {origin : opt.fold.Origin} :
      opt.ir.r src state.subst.deref = ok used →
      opt.fold.origin state.origins.deref used = ok origin →
      kind.selected origin = some field →
      opt.fold.subst1 state.subst.deref field = ok representative →
      PeepholeAliasOriginAt state dst representative (kind.instruction dst src)

private theorem alias_assignment_injective {before after : alloc.vec.Vec ssa.ValId} {dst representative : ssa.ValId}
    (identity : replacementId before.slice dst = dst) (nontrivial : representative ≠ dst)
    (assigned : opt.fold.subst_set before dst representative = ok after)
    {other found : ssa.ValId} (same : opt.fold.subst_set before other found = ok after) :
    other = dst ∧ found = representative := by
  have exactLookup := (peephole_alias_write assigned).1
  have key : other = dst := by
    by_contra different
    exact nontrivial (exactLookup.symm.trans (((peephole_alias_write same).2 dst (Ne.symm different)).trans identity))
  subst other
  exact ⟨rfl, (peephole_alias_write same).1.symm.trans exactLookup⟩

private theorem emitted_not_empty {before after : List ssa.SsaInstr}
    {last : ssa.SsaInstr} (empty : after = before) (emitted : after = before ++ [last]) : False := by
  have length := congrArg List.length (empty.symm.trans emitted)
  simp at length

theorem peephole_alias_origin {f g : ssa.SsaFunction} {facts learned : opt.facts.Facts}
    {fi : Usize} {lits : Slice ssa.LitNode} {instruction : ssa.SsaInstr}
    {before after : opt.fold.PeepholeState} {out final : alloc.vec.Vec ssa.SsaInstr} {dst representative : ssa.ValId}
    (ran : opt.fold.peephole_instr f facts fi lits instruction before out = ok (g, learned, after, final))
    (erased : final = out) (identity : replacementId before.subst.slice dst = dst)
    (changed : representative ≠ dst)
    (assigned : opt.fold.subst_set before.subst dst representative = ok after.subst) :
    PeepholeAliasOriginAt before dst representative instruction := by
  have matchAssignment {other found : ssa.ValId}
      (equalAssignment : opt.fold.subst_set before.subst other found = ok after.subst) :
      other = dst ∧ found = representative :=
    alias_assignment_injective identity changed assigned equalAssignment
  have empty := congrArg (fun result : alloc.vec.Vec ssa.SsaInstr => result.val) erased
  have erasedShape := peephole_instruction_erased ran empty
  have projection (kind : Projection) (d s : ssa.ValId)
      (shape : instruction = kind.instruction d s) : PeepholeAliasOriginAt before dst representative instruction := by
    obtain ⟨used, origin, field, value, remap, observed, selected, lookup, assigned⟩ :=
      peephole_erased_projection (shape ▸ ran) empty
    obtain ⟨destination, result⟩ := matchAssignment assigned
    rw [shape]
    rw [← destination, ← result]
    exact .projection remap observed selected lookup
  have float (conversion : FloatConversion) {dsts args : alloc.vec.Vec ssa.ValId} {fail : Option ssa.BlockId}
      (shape : instruction = .Prim dsts conversion.opcode args fail) :
      PeepholeAliasOriginAt before dst representative instruction := by
    have substituted := shape ▸ ran
    unfold opt.fold.peephole_instr at substituted
    rw [bind_eq_ok] at substituted
    obtain ⟨rewritten, remap, _⟩ := substituted
    have argumentRewrite := remap
    simp only [opt.ir.instr_subst_uses, alloc.vec.Vec.deref_mut, lift, bind_ok] at argumentRewrite
    change Std.bind (opt.ir.r_all args.slice before.subst.deref) _ = _ at argumentRewrite
    rw [bind_eq_ok] at argumentRewrite
    obtain ⟨rewrittenSlice, argsRun, finished⟩ := argumentRewrite
    cases Result.ok_injective finished
    obtain ⟨_, dCount, aCount, write, used, known, dest, read, observed, written⟩ :=
      peephole_erased_float_origin remap (shape ▸ ran) empty
    obtain ⟨destination, result⟩ := matchAssignment written
    have single {items : alloc.vec.Vec ssa.ValId} {value : ssa.ValId} (count : items.len = 1#usize)
        (found : items.val[0]? = some value) : items.val = [value] := by
      have length := congrArg UScalar.val count
      change items.val.length = 1 at length
      cases row : items.val with
      | nil => simp [row] at length
      | cons head rest =>
        have same := Option.some.inj (row ▸ found)
        have nil : rest = [] := List.length_eq_zero_iff.mp (by simpa [row] using length)
        rw [same, nil]
    rw [shape]
    rw [← destination, ← result]
    exact .float (single dCount dest) remap (single aCount read) observed
  cases instruction
  case BoxI64 d s =>
    obtain ⟨used, remap, _, _, changed | retained⟩ := peephole_box_i64 ran
    · obtain ⟨value, observed, assigned, _, _⟩ := changed
      obtain ⟨destination, result⟩ := matchAssignment assigned
      rw [← destination, ← result]
      exact .box remap observed
    · exact (emitted_not_empty empty retained.2.2).elim
  case UnboxI64 d s fail =>
    obtain ⟨used, remap, _, _, selected⟩ := peephole_unbox_i64 ran
    cases selected with
    | «alias» observed _ wrote =>
      obtain ⟨destination, result⟩ := matchAssignment wrote
      rw [← destination, ← result]
      exact .unbox remap observed
    | literal _ emitted => exact (emitted_not_empty empty emitted).elim
    | preserve _ emitted => exact (emitted_not_empty empty emitted).elim
  case TupleGet d s index => exact projection (.tuple index) d s rfl
  case ConsHead d s => exact projection .head d s rfl
  case ConsTail d s => exact projection .tail d s rfl
  case' Prim dsts op args fail =>
    cases op
    case FloatBox => exact float .box rfl
    case FloatUnbox => exact float .unbox rfl
    case FloatFromTerm => exact float .fromTerm rfl
  all_goals cases erasedShape

/-- A raw representative that differs from its source slot identifies
the exact origin read by the scan at the erased instruction. -/
theorem PeepholeExecution.raw_alias_origin {input output fi initial final}
    (run : PeepholeExecution input output fi initial final)
    (verified : ssa.verify.verify_code run.original = ok 0#u8)
    (fits : instructionCount run.original.blocks.val < 2 ^ 32)
    {id representative : ssa.ValId} (stored : replacementId run.rawSubstitution.slice id = representative)
    (changed : representative ≠ id) :
    ∃ (row : U32) (block : ssa.SsaBlock) (column : Usize) (instruction : ssa.SsaInstr)
      (start before : PeepholeRowState),
      run.original.blocks.val[row.val]? = some block ∧ block.instrs.val[column.val]? = some instruction ∧
      id ∈ verifierDestinations instruction ∧ PeepholeRowEntry run row start ∧
      PeepholeRow input.literals.deref fi block.instrs 0#usize start column.val before ∧
      PeepholeAliasOriginAt before.origins id representative instruction := by
  obtain ⟨row, block, column, instruction, start, before, after, rowAt, decoded, defines,
    entry, prefixCode, ran, assigned, empty⟩ := run.raw_alias_site verified fits stored changed
  have identity := (entry.destination_lookups rowAt decoded prefixCode ran verified fits defines).1
  exact ⟨row, block, column, instruction, start, before, rowAt, decoded, defines, entry, prefixCode,
    peephole_alias_origin ran empty identity changed assigned⟩

end BeamcProofs.Opt.FullPassSound.Fold
