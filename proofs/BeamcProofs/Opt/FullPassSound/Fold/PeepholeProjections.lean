import BeamcProofs.Opt.FullPassSound.Fold.PeepholeSweep
import BeamcProofs.Opt.FullPassSound.Fold.ReferenceRules
import BeamcProofs.Opt.FullPassSound.Fold.PeepholeIntegerErasure

namespace BeamcProofs.Opt.FullPassSound.Fold

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open BeamcProofs.Ssa (bind_eq_ok cast_usize vidx_ok)
open Spec

inductive Projection where
  | tuple (index : U32)
  | head
  | tail

def Projection.instruction : Projection → ssa.ValId → ssa.ValId → ssa.SsaInstr
  | .tuple index, dst, src => .TupleGet dst src index
  | .head, dst, src => .ConsHead dst src
  | .tail, dst, src => .ConsTail dst src

def Projection.selected : Projection → opt.fold.Origin → Option ssa.ValId
  | .tuple index, .Tuple members => members.val[index.val]?
  | .head, .Cons first _ => some first
  | .tail, .Cons _ last => some last
  | _, _ => none

/-- A projection with a recorded constructor emits no instruction. The
new substitution is the exact one resolved by the production replacement walk. -/
theorem peephole_projection_alias {kind : Projection} {dst src src' member : ssa.ValId}
    {lits : Slice ssa.LitNode} {fi : Usize}
    {f f' : ssa.SsaFunction} {facts facts' : opt.facts.Facts}
    {initial final : opt.fold.PeepholeState} {out out' : alloc.vec.Vec ssa.SsaInstr}
    {known : opt.fold.Origin}
    (remap : opt.ir.r src initial.subst.deref = ok src')
    (origin : opt.fold.origin initial.origins.deref src' = ok known)
    (selected : kind.selected known = some member)
    (run : opt.fold.peephole_instr f facts fi lits (kind.instruction dst src) initial out =
      ok (f', facts', final, out')) :
    ∃ replacement, opt.fold.subst1 initial.subst.deref member = ok replacement ∧
      opt.fold.subst_set initial.subst dst replacement = ok final.subst ∧
      final.origins = initial.origins ∧ out' = out ∧ f' = f ∧ facts' = facts := by
  have finish {substitution : alloc.vec.Vec ssa.ValId}
      (path : (do
        let replacement ← opt.fold.subst1 initial.subst.deref member
        let substituted ← opt.fold.subst_set initial.subst dst replacement
        ok substituted) = ok substitution)
      (output : ok (f, facts, (⟨substitution, initial.origins⟩ : opt.fold.PeepholeState), out) =
        ok (f', facts', final, out')) :
      ∃ replacement, opt.fold.subst1 initial.subst.deref member = ok replacement ∧
        opt.fold.subst_set initial.subst dst replacement = ok final.subst ∧
        final.origins = initial.origins ∧ out' = out ∧ f' = f ∧ facts' = facts := by
    rw [bind_eq_ok] at path
    obtain ⟨replacement, resolved, path⟩ := path
    rw [bind_eq_ok] at path
    obtain ⟨updated, written, path⟩ := path
    cases Result.ok_injective path
    cases Result.ok_injective output
    exact ⟨replacement, resolved, written, rfl, rfl, rfl, rfl⟩
  cases kind <;> cases known <;> simp only [Projection.selected, reduceCtorEq, Option.some.injEq] at selected
  all_goals simp only [Projection.instruction, opt.fold.peephole_instr, opt.ir.instr_subst_uses,
    remap, bind_ok, origin] at run
  case tuple.Tuple index members =>
    obtain ⟨within, atMember⟩ := List.getElem?_eq_some_iff.mp selected
    have inside : UScalar.cast .Usize index < alloc.vec.Vec.len members := by
      change (UScalar.cast .Usize index).val < members.val.length
      rwa [cast_usize]
    simp only [lift, bind_ok, ite_eq_left inside] at run
    have readMember (v : ssa.ValId) (found :
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ssa.ValId) members
          (UScalar.cast .Usize index) = ok v) : v = member := by
      obtain ⟨h, e⟩ := vidx_ok _ _ _ found
      have known : members.val[(UScalar.cast .Usize index).val]? = some v :=
        List.getElem?_eq_some_iff.mpr ⟨h, e.symm⟩
      rw [cast_usize] at known
      exact Option.some.inj (known.symm.trans selected)
    simp only [bind_eq_ok] at run
    obtain ⟨⟨function, updatedFacts, ins, code, aliases, origins, keep⟩, rewrite, output⟩ := run
    obtain ⟨⟨substitution, remains⟩, ⟨v, found, replacement, resolved, stored, written, updates⟩, formed⟩ := rewrite
    cases readMember v found
    cases Result.ok_injective updates
    cases Result.ok_injective formed
    refine finish ?_ output
    rw [resolved, bind_ok, written, bind_ok]
  all_goals
    subst member
    simp only [bind_eq_ok] at run
    obtain ⟨⟨function, updatedFacts, ins, code, aliases, origins, keep⟩, rewrite, output⟩ := run
    obtain ⟨⟨substitution, remains⟩, ⟨replacement, resolved, updated, stored, updates⟩, formed⟩ := rewrite
    cases Result.ok_injective updates
    cases Result.ok_injective formed
    refine finish ?_ output
    rw [resolved, bind_ok, stored, bind_ok]

/-- An empty projection chunk records exactly the selected constructor
field and the representative written by the real substitution walk. -/
theorem peephole_erased_projection {kind : Projection} {dst src : ssa.ValId}
    {lits : Slice ssa.LitNode} {fi : Usize} {f f' : ssa.SsaFunction} {facts facts' : opt.facts.Facts}
    {initial final : opt.fold.PeepholeState} {out out' : alloc.vec.Vec ssa.SsaInstr}
    (run : opt.fold.peephole_instr f facts fi lits (kind.instruction dst src) initial out =
      ok (f', facts', final, out'))
    (empty : out'.val = out.val) :
    ∃ remapped origin field representative,
      opt.ir.r src initial.subst.deref = ok remapped ∧
      opt.fold.origin initial.origins.deref remapped = ok origin ∧ kind.selected origin = some field ∧
      opt.fold.subst1 initial.subst.deref field = ok representative ∧
      opt.fold.subst_set initial.subst dst representative = ok final.subst := by
  have pushed {opcode : ssa.SsaInstr} {aliases : alloc.vec.Vec ssa.ValId} {origins : alloc.vec.Vec opt.fold.Origin}
      (finishes : (do
        let instructions ← alloc.vec.Vec.push out opcode
        ok (f, facts, (⟨aliases, origins⟩ : opt.fold.PeepholeState), instructions)) =
        ok (f', facts', final, out')) : False := by
    rw [bind_eq_ok] at finishes
    obtain ⟨code, appended, result⟩ := finishes
    cases Result.ok_injective result
    rw [BeamcProofs.Ssa.push_ok _ _ _ appended] at empty
    have lengths := congrArg List.length empty
    simp at lengths
  cases kind
  all_goals
    simp only [Projection.instruction, opt.fold.peephole_instr, opt.ir.instr_subst_uses, bind_eq_ok] at run
    obtain ⟨_, ⟨remapped, selectedRead, produced⟩, run⟩ := run
    cases Result.ok_injective produced
    obtain ⟨⟨fn, fx, opcode, code, aliases, origins, keep⟩, branch, finish⟩ := run
    rw [bind_eq_ok] at branch
    obtain ⟨origin, originRead, branch⟩ := branch
    cases origin <;> try solve
      | simp only [bind_ok] at branch
        cases Result.ok_injective branch
        exact (pushed finish).elim
  case tuple.refl.Tuple index members =>
    rw [bind_eq_ok] at branch
    obtain ⟨⟨substitution, retained⟩, selection, formed⟩ := branch
    cases Result.ok_injective formed
    simp only [lift, bind_ok] at selection
    split at selection
    swap
    · cases Result.ok_injective selection
      exact (pushed finish).elim
    rw [bind_eq_ok] at selection
    obtain ⟨field, readField, selection⟩ := selection
    rw [bind_eq_ok] at selection
    obtain ⟨representative, resolved, selection⟩ := selection
    rw [bind_eq_ok] at selection
    obtain ⟨next, assigned, selection⟩ := selection
    cases Result.ok_injective selection
    cases Result.ok_injective finish
    exact ⟨remapped, .Tuple members, field, representative, selectedRead, originRead,
      by simpa only [Projection.selected, cast_usize] using vector_index.mp readField, resolved, assigned⟩
  all_goals
    rw [bind_eq_ok] at branch
    obtain ⟨⟨substitution, retained⟩, selection, formed⟩ := branch
    cases Result.ok_injective formed
    rw [bind_eq_ok] at selection
    obtain ⟨representative, resolved, selection⟩ := selection
    rw [bind_eq_ok] at selection
    obtain ⟨next, assigned, selection⟩ := selection
    cases Result.ok_injective selection
    cases Result.ok_injective finish
    exact ⟨remapped, _, _, representative, selectedRead, originRead, rfl, resolved, assigned⟩

theorem cons_projection_values (runtime : Runtime World) (caller : Nat) (process : Process World)
    (head tail : FullVal) :
    Prim.eval runtime caller process .consHead [.cons head tail] = .values [head] process [] ∧
    Prim.eval runtime caller process .consTail [.cons head tail] = .values [tail] process [] :=
  ⟨rfl, rfl⟩

private def Projection.primitive : Projection → Prim
  | .tuple index => .tupleGet index.val
  | .head => .consHead
  | .tail => .consTail

def Projection.fieldValue : Projection → FullVal → Option FullVal
  | .tuple index, .tuple fields => fields[index.val]?
  | .head, .cons first _ => some first
  | .tail, .cons _ last => some last
  | _, _ => none

private theorem Projection.evaluates {kind : Projection} {constructor value : FullVal}
    (field : kind.fieldValue constructor = some value)
    (runtime : Runtime World) (caller : Nat) (process : Process World) :
    Prim.eval runtime caller process kind.primitive [constructor] = .values [value] process [] := by
  cases kind <;> cases constructor <;> simp only [Projection.fieldValue, reduceCtorEq, Option.some.injEq] at field
  case tuple.tuple index fields => exact tuple_projection_value runtime caller process field
  all_goals subst value; rfl

open FullMachine FullSsa Extracted Gvn
open CoreToFullSsa (blockPc operand slot)

/-- The constructor and field reads used by an erased projection. -/
def ProjectionOriginReads
    {input output fi initial final} {run : PeepholeExecution input output fi initial final}
    {coordinates : PeepholeCoordinates run} {source target : Program} {external : Exports}
    (linked : LinkedPeephole run coordinates source target external)
    (before compared : State World) (row : U32) (kind : Projection) (dst src : ssa.ValId) : Prop :=
  ∀ {scanned updated : PeepholeRowState} {used field representative : ssa.ValId}
  {origin : opt.fold.Origin},
  opt.fold.peephole_instr scanned.fn scanned.facts fi input.literals.deref (kind.instruction dst src)
    scanned.origins scanned.output = ok (updated.fn, updated.facts, updated.origins, updated.output) →
  opt.ir.r src scanned.origins.subst.deref = ok used →
  linked.OriginInstruction row scanned.output.val.length used origin →
  kind.selected origin = some field → opt.fold.subst1 scanned.origins.subst.deref field = ok representative →
  opt.fold.subst_set scanned.origins.subst dst representative = ok updated.origins.subst →
  replacementId run.resolved dst ≠ dst ∧
  ∃ constructor value, (operand linked.original.entry.params.val src).read before.frame.regs = some constructor ∧
    kind.fieldValue constructor = some value ∧
    compared.frame.regs (slot linked.original.entry.params.val (replacementId run.resolved dst)) = some value

/-- Replay the source projection erased by the actual constructor-origin
rule. The concrete field value is read through its final target slot. -/
theorem PairedPeephole.erase_projection {input output fi initial final}
    {run : PeepholeExecution input output fi initial final} {coordinates : PeepholeCoordinates run}
    {source target : Program} {external : Exports} {runtime : Runtime World}
    {linked : LinkedPeephole run coordinates source target external}
    {before compared : State World} (paired : PairedPeephole linked runtime before compared)
    {process : Process World} {args : List FullVal}
    (history : ReferenceRun linked.original.cfg runtime source process args before.stack before)
    {row : U32} {column : Nat} {block : ssa.SsaBlock} {kind : Projection} {dst src : ssa.ValId}
    (fits : run.original.blocks.val.length < 2 ^ 32)
    (rowAt : run.original.blocks.val[row.val]? = some block)
    (instructionAt : block.instrs.val[column]? = some (kind.instruction dst src))
    (piece : (coordinates.chunks row.val)[column]? = some [])
    (pc : before.frame.point.pc = blockPc run.original run.replacement.referenceBase row.val + column)
    (fieldRead : ProjectionOriginReads linked before compared row kind dst src) :
    ∃ after, step runtime source before = .next [] after ∧
      after.currentModule = before.currentModule ∧ after.frame.point.pc = before.frame.point.pc + 1 ∧
      PairedPeephole linked runtime after compared := by
  obtain ⟨_, entry, scanned⟩ := linked.visited_chunk history fits rowAt
    (List.getElem?_eq_some_iff.mp instructionAt).1.le piece pc
  obtain ⟨old, cursor, updated, readAt, visited, rewrite, prefixAt, suffixAt⟩ := scanned.origin
  cases Option.some.inj (readAt.symm.trans instructionAt)
  rw [List.append_nil, ← prefixAt] at suffixAt
  obtain ⟨used, origin, field, representative, remap, read, selected, resolved, assigned⟩ :=
    peephole_erased_projection rewrite suffixAt
  have live : origin ≠ .Unknown := by
    intro unknown
    subst origin
    cases kind <;> cases selected
  have provenance := linked.origin_instruction rowAt entry visited prefixAt read live
  obtain ⟨removed, constructor, value, operandRead, selects, saved⟩ :=
    fieldRead rewrite remap provenance selected resolved assigned
  obtain ⟨actual, atCode, lowered⟩ := linked.original.instruction_at rowAt instructionAt
  let body : PrimBlock := ⟨kind.primitive, [operand linked.original.entry.params.val src],
    [slot linked.original.entry.params.val dst], none⟩
  have exactCode : actual = .prim body := by
    cases kind <;> exact (Option.some.inj lowered).symm
  have moduleAt : before.currentModule = run.original.mod_atom.val := history.functionRun.inModule
  have loaded : (source.blocks before.currentModule)[before.frame.point.pc]? = some (.prim body) := by
    rw [moduleAt, pc, atCode, exactCode]
  have destination : verifierDestinations (kind.instruction dst src) = [dst] := by
    cases kind <;> rfl
  exact paired.erase_primitive fits moduleAt rowAt instructionAt destination piece pc loaded
    (args := [constructor]) (by simp [body, operandRead])
    (kind.evaluates selects runtime before.currentModule before.process) rfl removed saved

end BeamcProofs.Opt.FullPassSound.Fold
