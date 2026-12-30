import BeamcProofs.Opt.FullPassSound.Fold.SmallLiterals
import BeamcProofs.Opt.FullPassSound.Fold.PeepholeArithmetic
import BeamcProofs.Opt.FullPassSound.Fold.PeepholeScopedWrite

namespace BeamcProofs.Opt.FullPassSound.Fold

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open Spec FullMachine FullSsa Extracted Gvn
open CoreToFullSsa (blockPc slot)

/-- At an instruction boundary every fresh register with a verified
reaching definition realizes its recorded range. The scope guard excludes
physical registers containing extra arguments at function entry. -/
def ScopedFreshIntegerRegisters {program : Program} {f : ssa.SsaFunction} {base : Nat}
    (code : ReferenceFunctionCode program f base) (width : Nat) (integerFact : ssa.ValId → Prop)
    (pc : Nat) (regs : RegFile) : Prop :=
  ∀ {id : ssa.ValId} {value : Int64}, width ≤ id.val → integerFact id →
    ReferenceValueInScope code id pc → regs (slot code.entry.params.val id) = some (.i64 value) →
    fixMin ≤ value.toInt ∧ value.toInt ≤ fixMax

theorem ScopedFreshIntegerRegisters.entry {program : Program} {f : ssa.SsaFunction} {base : Nat}
    {code : ReferenceFunctionCode program f base} {width : Nat} {integerFact : ssa.ValId → Prop}
    (params : ∀ id ∈ code.entry.params.val, id.val < width) (regs : RegFile) :
    ScopedFreshIntegerRegisters code width integerFact base regs := by
  intro id _ fresh _ scope _
  obtain ⟨writer, ⟨row, column, block, destinations, rowAt, definitions, member, pc⟩, dominates⟩ := scope
  have atEntry : writer = base := dominates.elim (fun equal => equal) (fun blocked => (blocked .refl).elim)
  rw [atEntry] at pc
  have firstRow : row = 0 := by
    by_contra later
    have inside := (List.getElem?_eq_some_iff.mp rowAt).1
    have positive := CoreToFullSsa.blockPc_pos (base := base) (Nat.pos_of_ne_zero later) inside.le
    omega
  subst row
  have firstColumn : column = 0 := by
    simp [blockPc] at pc
    omega
  subst column
  change some block.params.val = some destinations at definitions
  have first := code.entryRead
  rw [List.head?_eq_getElem?] at first
  cases Option.some.inj (rowAt.symm.trans first)
  exact (Nat.not_lt_of_ge fresh (params id ((Option.some.inj definitions).symm ▸ member))).elim

/-- A verified write at an instruction's continuation is among the
physical destinations of that edge. All other previously defined fresh
registers keep their values. -/
theorem ScopedFreshIntegerRegisters.transfer {program : Program} {f : ssa.SsaFunction} {base : Nat}
    {code : ReferenceFunctionCode program f base} {width : Nat} {integerFact : ssa.ValId → Prop}
    {before after : RegFile} {point : Licm.SourcePoint f} {next : Nat} {writes : List Nat}
    (known : ScopedFreshIntegerRegisters code width integerFact (point.pc base) before)
    (rowsFit : f.blocks.val.length < 2 ^ 32)
    (edge : code.cfg.edge (point.pc base) next writes)
    (kept : ∀ physical, physical ∉ writes → after physical = before physical)
    (written : ∀ (id : ssa.ValId) (value : Int64), width ≤ id.val → integerFact id →
      slot code.entry.params.val id ∈ writes → after (slot code.entry.params.val id) = some (.i64 value) →
      fixMin ≤ value.toInt ∧ value.toInt ≤ fixMax) :
    ScopedFreshIntegerRegisters code width integerFact next after := by
  intro id value fresh declared scope actual
  by_cases assigned : slot code.entry.params.val id ∈ writes
  · exact written id value fresh declared assigned actual
  · rcases scope_before_or_written edge scope with earlier | writer
    · rw [kept _ assigned] at actual
      exact known fresh declared earlier actual
    · exact (assigned (reference_edge_writes_definition code rowsFit point edge writer)).elim

theorem ScopedFreshIntegerRegisters.no_fresh_writes {program : Program} {f : ssa.SsaFunction} {base : Nat}
    {code : ReferenceFunctionCode program f base} {width : Nat} {integerFact : ssa.ValId → Prop}
    {before after : RegFile} {point : Licm.SourcePoint f} {next : Nat} {writes : List Nat}
    (known : ScopedFreshIntegerRegisters code width integerFact (point.pc base) before)
    (rowsFit : f.blocks.val.length < 2 ^ 32)
    (edge : code.cfg.edge (point.pc base) next writes)
    (effect : RegisterEffect before after writes)
    (old : ∀ id : ssa.ValId, slot code.entry.params.val id ∈ writes → id.val < width) :
    ScopedFreshIntegerRegisters code width integerFact next after := by
  apply known.transfer rowsFit edge effect.unchanged
  intro id _ fresh _ changed _
  exact (Nat.not_lt_of_ge fresh (old id changed)).elim

/-- A saving call advances the suspended frame to its verified continuation.
No fresh slot belongs to the eventual call result vector. -/
theorem ScopedFreshIntegerRegisters.continuation {program : Program} {f : ssa.SsaFunction} {base : Nat}
    {code : ReferenceFunctionCode program f base} {width : Nat} {integerFact : ssa.ValId → Prop}
    {regs : RegFile} {point : Licm.SourcePoint f} {next : Nat} {writes : List Nat}
    (known : ScopedFreshIntegerRegisters code width integerFact (point.pc base) regs)
    (rowsFit : f.blocks.val.length < 2 ^ 32)
    (edge : code.cfg.edge (point.pc base) next writes)
    (old : ∀ id : ssa.ValId, slot code.entry.params.val id ∈ writes → id.val < width) :
    ScopedFreshIntegerRegisters code width integerFact next regs := by
  apply known.transfer rowsFit edge (fun _ _ => rfl)
  intro id _ fresh _ changed _
  exact (Nat.not_lt_of_ge fresh (old id changed)).elim

/-- The sequential edge of a lowered primitive assigns the actual
replacement list, so no other fresh range needs to be re-established. -/
theorem ScopedFreshIntegerRegisters.primitive {program : Program} {f : ssa.SsaFunction} {base column : Nat}
    {row : U32}
    {code : ReferenceFunctionCode program f base} {block : ssa.SsaBlock} {opcode : ssa.SsaInstr}
    {body : PrimBlock} {width : Nat} {integerFact : ssa.ValId → Prop} {before after : RegFile}
    (known : ScopedFreshIntegerRegisters code width integerFact (blockPc f base row.val + column) before)
    (rowsFit : f.blocks.val.length < 2 ^ 32)
    (atRow : f.blocks.val[row.val]? = some block) (atInstruction : block.instrs.val[column]? = some opcode)
    (compiled : CoreToFullSsa.instr f base code.entry.params.val opcode code.link = some (.prim body))
    (effect : RegisterEffect before after body.replacements)
    (written : ∀ (id : ssa.ValId) (value : Int64), width ≤ id.val → integerFact id →
      slot code.entry.params.val id ∈ body.replacements → after (slot code.entry.params.val id) = some (.i64 value) →
      fixMin ≤ value.toInt ∧ value.toInt ≤ fixMax) :
    ScopedFreshIntegerRegisters code width integerFact (blockPc f base row.val + (column + 1)) after := by
  let point : Licm.SourcePoint f := ⟨row, block, atRow, column, (List.getElem?_eq_some_iff.mp atInstruction).1.le⟩
  obtain ⟨actual, loaded, lower⟩ := code.instruction_at atRow atInstruction
  cases Option.some.inj (lower.symm.trans compiled)
  have edge : code.cfg.edge (point.pc base) (blockPc f base row.val + (column + 1)) body.replacements := by
    change (blockPc f base row.val + (column + 1), body.replacements) ∈ _
    rw [← Nat.add_assoc]
    simp only [Licm.SourcePoint.pc, point, ReferenceFunctionCode.cfg, FunctionCfg.ofProgram, loaded, primitiveSuccessors]
    exact List.mem_cons_self
  intro id value fresh fact available read
  exact known.transfer rowsFit edge effect.unchanged written fresh fact available read

theorem integer_prefix_register_effect (params : List ssa.ValId) (regs : RegFile)
    (constants : List (ssa.ValId × I64)) :
    RegisterEffect regs (constants.foldl (fun file (dst, number) => file.write (slot params dst)
      (.i64 (Int64.ofInt number.val))) regs) (constants.map (fun item => slot params item.1)) := by
  induction constants generalizing regs with
  | nil => exact .nil regs
  | cons head tail ih =>
    exact (RegisterEffect.write regs (slot params head.1) (.i64 (Int64.ofInt head.2.val))).append (ih _)

/-- Production can allocate a raw arithmetic result whose fact is Any.
A SmallInt fact supplied by the actual allocator certifies a fixnum while
an unclassified i64 result need only fit the signed machine word. -/
theorem fresh_arithmetic_register_value {op : I64Op}
    {left right result : Int64} {al ah bl bh lo hi : I64}
    (leftRange : al.val ≤ left.toInt ∧ left.toInt ≤ ah.val)
    (rightRange : bl.val ≤ right.toInt ∧ right.toInt ≤ bh.val)
    (computed : result.toInt = op.eval left.toInt right.toInt)
    (fact : opt.facts.arith_proven_small (i64ArithmeticCode op) (.SmallInt al ah) (.SmallInt bl bh) =
      ok (some (.SmallInt lo hi))) :
    fixMin ≤ result.toInt ∧ result.toInt ≤ fixMax := by
  have valid := FactsProofs.arith_proven_small_sound (i64ArithmeticCode op) (.SmallInt al ah) (.SmallInt bl bh)
  rw [fact, WP.spec_ok] at valid
  obtain ⟨floor, ceiling, _, lower, _, upper, range⟩ := valid _ rfl
  have answer := range left.toInt right.toInt leftRange rightRange
  have exactOp : FactsProofs.opInt (i64ArithmeticCode op) left.toInt right.toInt =
      op.eval left.toInt right.toInt := by
    cases op <;> rfl
  rw [exactOp, ← computed] at answer
  exact ⟨lower.trans answer.1, answer.2.trans upper⟩

end BeamcProofs.Opt.FullPassSound.Fold
