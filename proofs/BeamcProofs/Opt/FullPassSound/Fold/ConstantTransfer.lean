import BeamcProofs.Opt.FullPassSound.Fold.SmallLiterals
import BeamcProofs.Opt.Extracted.CoreToFullSsa

namespace BeamcProofs.Opt.FullPassSound.Fold

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open BeamcProofs.Ssa (push_ok)
open Spec FullMachine FullSsa Extracted
open CoreToFullSsa (slot)
open FactsProofs (gamma)

local elab "coreLowering%" helper:ident : term => do
  let namespaceName := `BeamcProofs.Opt.Extracted.CoreToFullSsa
  Lean.mkConstWithLevelParams (Lean.mkPrivateNameCore namespaceName (namespaceName.append helper.getId))

theorem singleton_transfer_facts {realized : Nat → Nat → FullVal → Prop} {fi : Usize}
    {dst : ssa.ValId} {fact : witness.ValFact} {destinations : alloc.vec.Vec ssa.ValId}
    {results : alloc.vec.Vec witness.ValFact}
    (defines : alloc.vec.Vec.push (alloc.vec.Vec.new ssa.ValId) dst = ok destinations)
    (learns : alloc.vec.Vec.push (alloc.vec.Vec.new witness.ValFact) fact = ok results)
    (correct : ∀ value, realized fi.val dst.val value → gamma fact (factValue value)) :
    TransferFacts realized fi destinations results := by
  have ds : destinations.val = [dst] := push_ok _ _ _ defines
  have fs : results.val = [fact] := push_ok _ _ _ learns
  intro index id learned value selected known seen
  rw [ds] at selected
  rw [fs] at known
  cases index with
  | zero =>
    cases Option.some.inj selected
    cases Option.some.inj known
    exact correct _ seen
  | succ n =>
    simp at selected

/-- Relate the extracted ConstSmall transfer to its actual boxed or raw
reference constant. The permitted types and encoding are the production
well-formedness checks for this instruction. -/
theorem const_small_fact {f : ssa.SsaFunction} {base : Nat} {entry : List ssa.ValId}
    {link : CoreToFullSsa.Link} {dst : ssa.ValId} {n : I64} {word : U64} {body : Block}
    (typed : f.val_types.val[dst.val]? = some .Term ∨ f.val_types.val[dst.val]? = some .I64)
    (encoded : abi.encode_small n = ok (some word))
    (compiled : CoreToFullSsa.instr f base entry (.ConstSmall dst n) link = some body) :
    ∃ value, body = .prim ⟨.move, [.constant value], [slot entry dst], none⟩ ∧
      gamma (.SmallInt n n) (factValue value) := by
  rcases typed with term | raw
  · rw [CoreToFullSsa.instr_term_small term] at compiled
    exact ⟨.int n.val, (Option.some.inj compiled).symm, le_refl _, le_refl _⟩
  · have bounds : -(2 ^ 63 : Int) ≤ n.val ∧ n.val < 2 ^ 63 := by
      have range := small_literal_fits encoded
      unfold fixMin fixMax at range
      omega
    have norm := Int64.toInt_ofInt_of_le bounds.1 bounds.2
    have exactCode : CoreToFullSsa.instr f base entry (.ConstSmall dst n) link =
        some (.prim ⟨.move, [.constant (.i64 (Int64.ofInt n.val))], [slot entry dst], none⟩) := by
      have small : (coreLowering% smallValue) f dst n.val = some (.i64 (Int64.ofInt n.val)) := by
        change (match f.val_types.val[dst.val]? with
          | some .Term => some (FullVal.int n.val)
          | some .I64 => some (FullVal.i64 (Int64.ofInt n.val))
          | some .Bool => if n.val = 0 then some (.bool false) else if n.val = 1 then some (.bool true) else none
          | _ => none) = _
        rw [raw]
      change ((coreLowering% smallValue) f dst n.val).bind
        (fun value => some ((coreLowering% operation) entry .move dst [.constant value] none)) = _
      rw [small]
      rfl
    refine ⟨.i64 (Int64.ofInt n.val), Option.some.inj (compiled.symm.trans exactCode), ?_⟩
    change n.val ≤ (Int64.ofInt n.val).toInt ∧ (Int64.ofInt n.val).toInt ≤ n.val
    rw [norm]
    exact ⟨le_refl _, le_refl _⟩

theorem transfer_const_small {realized : Nat → Nat → FullVal → Prop} {fi : Usize}
    {f : ssa.SsaFunction} {lits : Slice ssa.LitNode} {vals : Slice witness.ValFact}
    {rets : Slice (alloc.vec.Vec witness.ValFact)} {dst : ssa.ValId} {n : I64}
    {destinations : alloc.vec.Vec ssa.ValId} {results : alloc.vec.Vec witness.ValFact}
    (defines : opt.ir.instr_defs (.ConstSmall dst n) (alloc.vec.Vec.new ssa.ValId) = ok destinations)
    (learns : opt.facts.transfer f lits (.ConstSmall dst n) vals rets
      (alloc.vec.Vec.new witness.ValFact) = ok results)
    (correct : ∀ value, realized fi.val dst.val value → gamma (.SmallInt n n) (factValue value)) :
    TransferFacts realized fi destinations results :=
  singleton_transfer_facts defines learns correct

theorem transfer_const_atom {realized : Nat → Nat → FullVal → Prop} {fi : Usize}
    {f : ssa.SsaFunction} {lits : Slice ssa.LitNode} {vals : Slice witness.ValFact}
    {rets : Slice (alloc.vec.Vec witness.ValFact)} {dst : ssa.ValId} {id : U32}
    {destinations : alloc.vec.Vec ssa.ValId} {results : alloc.vec.Vec witness.ValFact}
    (defines : opt.ir.instr_defs (.ConstAtom dst id) (alloc.vec.Vec.new ssa.ValId) = ok destinations)
    (learns : opt.facts.transfer f lits (.ConstAtom dst id) vals rets
      (alloc.vec.Vec.new witness.ValFact) = ok results)
    (correct : ∀ value, realized fi.val dst.val value → value = .atom id.val) :
    TransferFacts realized fi destinations results :=
  singleton_transfer_facts defines learns (fun value seen => by rw [correct value seen]; rfl)

theorem transfer_const_nil {realized : Nat → Nat → FullVal → Prop} {fi : Usize}
    {f : ssa.SsaFunction} {lits : Slice ssa.LitNode} {vals : Slice witness.ValFact}
    {rets : Slice (alloc.vec.Vec witness.ValFact)} {dst : ssa.ValId}
    {destinations : alloc.vec.Vec ssa.ValId} {results : alloc.vec.Vec witness.ValFact}
    (defines : opt.ir.instr_defs (.ConstNil dst) (alloc.vec.Vec.new ssa.ValId) = ok destinations)
    (learns : opt.facts.transfer f lits (.ConstNil dst) vals rets
      (alloc.vec.Vec.new witness.ValFact) = ok results)
    (correct : ∀ value, realized fi.val dst.val value → value = .nil) :
    TransferFacts realized fi destinations results :=
  singleton_transfer_facts defines learns (fun value seen => by rw [correct value seen]; trivial)

theorem transfer_const_float {realized : Nat → Nat → FullVal → Prop} {fi : Usize}
    {f : ssa.SsaFunction} {lits : Slice ssa.LitNode} {vals : Slice witness.ValFact}
    {rets : Slice (alloc.vec.Vec witness.ValFact)} {dst : ssa.ValId} {bits : U64}
    {destinations : alloc.vec.Vec ssa.ValId} {results : alloc.vec.Vec witness.ValFact}
    (defines : opt.ir.instr_defs (.ConstFloatBits dst bits) (alloc.vec.Vec.new ssa.ValId) = ok destinations)
    (learns : opt.facts.transfer f lits (.ConstFloatBits dst bits) vals rets
      (alloc.vec.Vec.new witness.ValFact) = ok results)
    (correct : ∀ value, realized fi.val dst.val value → factValue value = .float) :
    TransferFacts realized fi destinations results :=
  singleton_transfer_facts defines learns (fun value seen => by rw [correct value seen]; trivial)

end BeamcProofs.Opt.FullPassSound.Fold
