import BeamcProofs.Opt.FullPassSound.Fold.EdgeRanges
import BeamcProofs.Opt.FullPassSound.Fold.PrimitiveTransfer
import BeamcProofs.Opt.FullPassSound.Fold.DivisionFacts
import BeamcProofs.Opt.FullPassSound.Fold.RemainderFacts
import BeamcProofs.Opt.FullPassSound.Fold.BitwiseFacts
import BeamcProofs.Opt.FullPassSound.Fold.RederiveInstructions

namespace BeamcProofs.Opt.FullPassSound.Fold

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open Spec FullSsa Extracted Gvn
open BeamcProofs.Ssa (bind_eq_ok push_ok cast_usize)
open FactsProofs (gamma)

private theorem well_formed_singleton {out : alloc.vec.Vec witness.ValFact} {fact : witness.ValFact}
    (fit : FactWellFormed fact) (pushed : alloc.vec.Vec.push (alloc.vec.Vec.new _) fact = ok out) :
    ∀ learned ∈ out.val, FactWellFormed learned := by
  intro learned member
  rw [push_ok _ _ _ pushed] at member
  change learned ∈ [fact] at member
  rw [List.mem_singleton.mp member]
  exact fit

private theorem well_formed_literal {lits : Slice ssa.LitNode} {id : U32} {fact : witness.ValFact}
    (read : opt.facts.lit_fact lits id = ok fact) : FactWellFormed fact := by
  simp only [opt.facts.lit_fact, lift, bind_ok] at read
  split at read
  · cases Result.ok_injective read
    trivial
  · rw [bind_eq_ok] at read
    obtain ⟨node, _, read⟩ := read
    cases node <;> try (cases Result.ok_injective read; trivial)
    case Small n =>
      rw [bind_eq_ok] at read
      obtain ⟨fitted, stays, read⟩ := read
      cases fitted with
      | none => cases Result.ok_injective read; trivial
      | some small => cases Result.ok_injective read; exact produced_small_well_formed stays

private theorem well_formed_bool {result : U8} {fact : witness.ValFact}
    (run : opt.facts.bool_fact result = ok fact) : FactWellFormed fact := by
  unfold opt.facts.bool_fact at run
  split at run <;> try split at run
  all_goals
    cases Result.ok_injective run
    trivial

private theorem usual_division_fact_range {left right result : witness.ValFact}
    (leftFits : FactWellFormed left) (rightFits : FactWellFormed right)
    (ran : opt.facts.div_fact left right = ok result) : FactWellFormed result := by
  cases left <;> cases right
  all_goals try solve
    | simp only [opt.facts.div_fact, FactsProofs.int_range_eq, bind_ok] at ran
      cases Result.ok_injective ran
      trivial
  case SmallInt.SmallInt a b c d =>
    exact (reference_division_fact (left := .SmallInt a b) (right := .SmallInt c d) (x := a.val) (y := c.val)
      ⟨le_rfl, leftFits.2.1⟩ ⟨le_rfl, rightFits.2.1⟩ ran).2

private theorem usual_remainder_fact_range {left right result : witness.ValFact}
    (leftFits : FactWellFormed left) (rightFits : FactWellFormed right)
    (ran : opt.facts.rem_fact left right = ok result) : FactWellFormed result := by
  cases left <;> cases right
  all_goals try solve
    | simp only [opt.facts.rem_fact, FactsProofs.int_range_eq, bind_ok] at ran
      cases Result.ok_injective ran
      trivial
  case SmallInt.SmallInt a b c d =>
    exact (reference_remainder_fact (left := .SmallInt a b) (right := .SmallInt c d) (x := a.val) (y := c.val)
      ⟨le_rfl, leftFits.2.1⟩ ⟨le_rfl, rightFits.2.1⟩ ran).2
  all_goals
    rename_i c d
    have ranAny : opt.facts.rem_fact .Any (.SmallInt c d) = ok result := by
      simpa only [opt.facts.rem_fact, FactsProofs.int_range_eq, bind_ok] using ran
    exact (reference_remainder_fact (left := .Any) (right := .SmallInt c d) (x := 0) (y := c.val)
      trivial ⟨le_rfl, rightFits.2.1⟩ ranAny).2

private theorem prim_fact_range {op : ssa.PrimOp} {args : Slice ssa.ValId} {vals : Slice witness.ValFact}
    {result : witness.ValFact}
    (valsFit : ∀ fact ∈ vals.val, FactWellFormed fact)
    (supported : ∀ unit flags, op ≠ .BsGet .Integer unit flags)
    (computed : opt.facts.prim_fact op args vals = ok result) : FactWellFormed result := by
  have validArg {id fact} (read : opt.facts.get vals id = ok fact) : FactWellFormed fact :=
    get_fact_range valsFit read
  cases op <;> try (cases Result.ok_injective computed; trivial)
  case TypeTest =>
    simp only [opt.facts.prim_fact] at computed
    split at computed
    · obtain ⟨_, _, _, _, _, _, read⟩ := by simpa only [bind_eq_ok] using computed
      exact well_formed_bool read
    · cases Result.ok_injective computed
      trivial
  case TestArity =>
    simp only [opt.facts.prim_fact] at computed
    split at computed
    · obtain ⟨_, _, _, _, _, _, read⟩ := by simpa only [bind_eq_ok] using computed
      exact well_formed_bool read
    · cases Result.ok_injective computed
      trivial
  case Cmp =>
    simp only [opt.facts.prim_fact] at computed
    split at computed
    · simp only [bind_eq_ok] at computed
      obtain ⟨_, _, _, _, _, _, _, _, _, _, read⟩ := computed
      exact well_formed_bool read
    · cases Result.ok_injective computed
      trivial
  case IntBitOp bop =>
    cases bop with
    | Band | Bor | Bxor =>
      simp only [opt.facts.prim_fact] at computed
      split at computed
      · simp only [bind_eq_ok] at computed
        obtain ⟨_, _, vf, hvf, _, _, vf1, hvf1, hbit⟩ := computed
        exact bit_binary_fact_well_formed (validArg hvf) (validArg hvf1) hbit
      · cases Result.ok_injective computed; trivial
    | Bnot =>
      simp only [opt.facts.prim_fact] at computed
      split at computed
      · simp only [bind_eq_ok] at computed
        obtain ⟨_, _, vf, hvf, hbnot⟩ := computed
        exact bnot_fact_well_formed (validArg hvf) hbnot
      · cases Result.ok_injective computed; trivial
    | Shl k | Sar k =>
      simp only [opt.facts.prim_fact] at computed
      split at computed
      · simp only [bind_eq_ok, lift, bind_ok] at computed
        obtain ⟨_, _, vf, hvf, hsh⟩ := computed
        have hkFit : FactWellFormed (.SmallInt (UScalar.hcast .I64 k) (UScalar.hcast .I64 k)) := by
          have hkVal : (UScalar.hcast .I64 k : I64).val = k.val := by
            rw [UScalar.hcast_val_eq]
            have hlt : k.val < 2 ^ 8 := by scalar_tac
            change ((k.val : Int).bmod (2 ^ 64)) = k.val
            exact Int.bmod_eq_of_le (by omega) (by omega)
          have hlt : k.val < 2 ^ 8 := by scalar_tac
          have hfix1 : fixMin = -(2 ^ 59 : Int) := rfl
          have hfix2 : fixMax = 2 ^ 59 - 1 := rfl
          show fixMin ≤ (UScalar.hcast .I64 k : I64).val ∧
            (UScalar.hcast .I64 k : I64).val ≤ (UScalar.hcast .I64 k : I64).val ∧
            (UScalar.hcast .I64 k : I64).val ≤ fixMax
          omega
        exact shift_fact_well_formed (validArg hvf) hkFit hsh
      · cases Result.ok_injective computed; trivial
  case Bif builtin m n =>
    cases builtin with
    | TupleSize | ByteSize | BitSize =>
      simp only [opt.facts.prim_fact, bind_eq_ok] at computed
      obtain ⟨top, checked, same⟩ := computed
      cases Result.ok_injective same
      have bound := (WP.spec_ok top).mp (checked ▸ FactsProofs.fix_max_spec)
      show fixMin ≤ (0#i64 : I64).val ∧ (0#i64 : I64).val ≤ top.val ∧ top.val ≤ fixMax
      rw [bound]
      decide
    | Band | Bor | Bxor =>
      simp only [opt.facts.prim_fact] at computed
      split at computed
      · simp only [bind_eq_ok] at computed
        obtain ⟨_, _, vf, hvf, _, _, vf1, hvf1, hbit⟩ := computed
        exact bit_binary_fact_well_formed (validArg hvf) (validArg hvf1) hbit
      · cases Result.ok_injective computed; trivial
    | Bsl | Bsr =>
      simp only [opt.facts.prim_fact] at computed
      split at computed
      · simp only [bind_eq_ok] at computed
        obtain ⟨_, _, vf, hvf, _, _, vf1, hvf1, hsh⟩ := computed
        exact shift_fact_well_formed (validArg hvf) (validArg hvf1) hsh
      · cases Result.ok_injective computed; trivial
    | Bnot =>
      simp only [opt.facts.prim_fact] at computed
      split at computed
      · simp only [bind_eq_ok] at computed
        obtain ⟨_, _, vf, hvf, hbnot⟩ := computed
        exact bnot_fact_well_formed (validArg hvf) hbnot
      · cases Result.ok_injective computed; trivial
    | Rem =>
      simp only [opt.facts.prim_fact] at computed
      split at computed
      · simp only [bind_eq_ok] at computed
        obtain ⟨_, _, vf, hvf, _, _, vf1, hvf1, hrem⟩ := computed
        exact usual_remainder_fact_range (validArg hvf) (validArg hvf1) hrem
      · cases Result.ok_injective computed; trivial
    | Div =>
      simp only [opt.facts.prim_fact] at computed
      split at computed
      · simp only [bind_eq_ok] at computed
        obtain ⟨_, _, vf, hvf, _, _, vf1, hvf1, hdiv⟩ := computed
        exact usual_division_fact_range (validArg hvf) (validArg hvf1) hdiv
      · cases Result.ok_injective computed; trivial
    | Element | Hd | Tl | MathSqrt | Trunc =>
      cases Result.ok_injective computed; trivial
  case BsGet kind unit flags =>
    cases kind <;> try (cases Result.ok_injective computed; trivial)
    exact (supported unit flags rfl).elim

private theorem well_formed_direct_return {returns : FactRows} {id index : Nat}
    (known : FactRowsWellFormed returns) :
    FactWellFormed (directReturnFact returns.deref id index) := by
  unfold directReturnFact
  rw [FactsCheckProofs.deref_val]
  cases stored : returns.val[id]? with
  | none => trivial
  | some row =>
    change FactWellFormed (row.val[index]?.getD .Any)
    cases read : row.val[index]? with
    | none => trivial
    | some claim => exact known stored read

theorem rederive_transfer_ranges {program : Program} {f : ssa.SsaFunction} {base row column : Nat}
    {code : ReferenceFunctionCode program f base} {block : ssa.SsaBlock} {instr : ssa.SsaInstr}
    {lits : alloc.vec.Vec ssa.LitNode} {table out : TransferOutputs} {returns : FactRows}
    (atRow : f.blocks.val[row]? = some block) (atInstr : block.instrs.val[column]? = some instr)
    (constantsFit : ∀ dst n, instr = .ConstSmall dst n → fixMin ≤ n.val ∧ n.val ≤ fixMax)
    (tableFits : ∀ fact ∈ table.val, FactWellFormed fact)
    (returnsFit : FactRowsWellFormed returns)
    (run : opt.facts.transfer f lits.deref instr table.deref returns.deref
      (alloc.vec.Vec.new witness.ValFact) = ok out) :
    ∀ {index : Nat} {fact : witness.ValFact}, out.val[index]? = some fact → FactWellFormed fact := by
  have valid {id fact} (read : opt.facts.get table.deref id = ok fact) : FactWellFormed fact :=
    get_fact_range (fun x h => tableFits x (by simpa only [FactsCheckProofs.deref_val] using h)) read
  suffices ∀ fact ∈ out.val, FactWellFormed fact by
    intro index fact stored
    exact this fact (List.mem_of_getElem? stored)
  cases instr <;> simp only [opt.facts.transfer, lift, bind_ok] at run
  all_goals try first
    | (cases Result.ok_injective run; intro _ member; cases member)
    | exact well_formed_singleton (by trivial) run
  case ConstSmall dst n =>
    obtain ⟨lower, upper⟩ := constantsFit dst n rfl
    exact well_formed_singleton (fact := .SmallInt n n) ⟨lower, le_rfl, upper⟩ run
  case ConstLiteral dst lit =>
    rw [bind_eq_ok] at run
    obtain ⟨fact, computed, pushed⟩ := run
    exact well_formed_singleton (well_formed_literal computed) pushed
  case BoxI64 =>
    rw [bind_eq_ok] at run
    obtain ⟨source, read, run⟩ := run
    rw [bind_eq_ok] at run
    obtain ⟨_, _, run⟩ := run
    split at run
    · exact well_formed_singleton (valid read) run
    · exact well_formed_singleton (by trivial) run
  case UnboxI64 =>
    rw [bind_eq_ok] at run
    obtain ⟨source, read, run⟩ := run
    rw [bind_eq_ok] at run
    obtain ⟨_, _, run⟩ := run
    split at run
    · exact well_formed_singleton (valid read) run
    · rw [bind_eq_ok] at run
      obtain ⟨_, bounds, pushed⟩ := run
      exact well_formed_singleton (fix_range_well_formed bounds) pushed
  case CallDirect =>
    intro fact member
    obtain ⟨index, found⟩ := List.mem_iff_getElem?.mp member
    rw [direct_return_facts run found, cast_usize]
    exact well_formed_direct_return returnsFit
  case Prim dsts op args exit =>
    intro fact member
    have shape := primitive_outputs run fact member
    split at shape
    · apply prim_fact_range (valsFit := fun x h => tableFits x (by simpa only [FactsCheckProofs.deref_val] using h)) (computed := shape)
      intro unit flags impossible
      subst op
      obtain ⟨body, _, compiled⟩ := code.instruction_at atRow atInstr
      cases compiled
    · subst fact
      trivial
  case RecvPeek =>
    rw [bind_eq_ok] at run
    obtain ⟨first, pushed, run⟩ := run
    intro fact member
    rw [push_ok _ _ _ run, push_ok _ _ _ pushed] at member
    change fact ∈ [witness.ValFact.Any, .Any] at member
    simp only [List.mem_cons, List.mem_nil_iff] at member
    rcases member with rfl | rfl | impossible
    all_goals trivial
  all_goals
    simp only [bind_eq_ok] at run
    obtain ⟨lhs, left, rhs, right, run⟩ := run
  case CmpEq | CmpLt =>
    obtain ⟨_, _, _, result, pushed⟩ := run
    exact well_formed_singleton (well_formed_bool result) pushed
  case IntDiv =>
    obtain ⟨_, computed, pushed⟩ := run
    exact well_formed_singleton (usual_division_fact_range (valid left) (valid right) computed) pushed
  case IntRem =>
    obtain ⟨_, computed, pushed⟩ := run
    exact well_formed_singleton (usual_remainder_fact_range (valid left) (valid right) computed) pushed
  all_goals
    split at run
    · simp only [bind_eq_ok] at run
      obtain ⟨_, _, _, computed, pushed⟩ := run
      exact well_formed_singleton (arithmetic_well_formed computed) pushed
    · simp only [bind_eq_ok] at run
      obtain ⟨_, computed, pushed⟩ := run
      exact well_formed_singleton (arithmetic_well_formed computed) pushed

end BeamcProofs.Opt.FullPassSound.Fold
