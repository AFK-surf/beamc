import BeamcProofs.Opt.Extracted.FactOperands

namespace BeamcProofs.Opt.Extracted.FactReadCongr

open Aeneas Aeneas.Std Result BeamcCore.Opt
open BeamcCore.Opt.InterfProofs (spec_iff_ok)
open BeamcCore.Opt.FactsCheckProofs (VF get_eq getP)
open BeamcProofs.Ssa (deref_val)
open FactOperands (args_uses pair_uses solo_uses)

private theorem primitive_reads {a b : Slice VF} {args : Slice ssa.ValId}
    (same : ∀ v ∈ args.val, opt.facts.get a v = opt.facts.get b v) (op : ssa.PrimOp) :
    opt.facts.prim_fact op args a = opt.facts.prim_fact op args b := by
  have index {i : Usize} (inside : i.val < args.val.length) :=
    (spec_iff_ok _ _).1 (Slice.index_usize_spec args i inside)
  cases op <;> try rfl
  case TypeTest test =>
    simp only [opt.facts.prim_fact]
    split
    · rename_i arity
      have len : args.val.length = 1 := by
        simpa using congrArg UScalar.val arity
      obtain ⟨arg, read, atIndex⟩ := index (i := 0#usize) (by rw [len]; decide)
      rw [read]
      simp only [bind_ok, same arg (atIndex.symm ▸ List.getElem_mem _)]
    · rfl
  case TestArity ar =>
    simp only [opt.facts.prim_fact]
    split
    · rename_i arity
      have len : args.val.length = 1 := by
        simpa using congrArg UScalar.val arity
      obtain ⟨arg, read, atIndex⟩ := index (i := 0#usize) (by rw [len]; decide)
      rw [read]
      simp only [bind_ok, same arg (atIndex.symm ▸ List.getElem_mem _)]
    · rfl
  case Cmp cmp =>
    simp only [opt.facts.prim_fact]
    split
    · rename_i arity
      have len : args.val.length = 2 := by
        simpa using congrArg UScalar.val arity
      obtain ⟨first, read0, at0⟩ := index (i := 0#usize) (by rw [len]; decide)
      obtain ⟨second, read1, at1⟩ := index (i := 1#usize) (by rw [len]; decide)
      simp only [read0, read1, bind_ok, same first (at0.symm ▸ List.getElem_mem _),
        same second (at1.symm ▸ List.getElem_mem _)]
    · rfl
  case BsGet kind width flags =>
    cases kind <;> try rfl
    simp only [opt.facts.prim_fact, opt.facts.bs_int_fact]
    by_cases arity : args.len = 2#usize
    · have len : args.val.length = 2 := by
        simpa using congrArg UScalar.val arity
      obtain ⟨arg, read, atIndex⟩ := index (i := 1#usize) (by rw [len]; decide)
      simp only [arity, bne_self_eq_false, Bool.false_eq_true, ite_false, read, bind_ok,
        same arg (atIndex.symm ▸ List.getElem_mem _)]
    · have different : (args.len != 2#usize) = true := by simpa using arity
      simp only [different, ite_true]
  case IntBitOp bop =>
    cases bop <;> simp only [opt.facts.prim_fact] <;> split
    all_goals try rfl
    all_goals
      rename_i arity
      try
        (have len : args.val.length = 2 := by simpa using congrArg UScalar.val arity
         obtain ⟨first, read0, at0⟩ := index (i := 0#usize) (by rw [len]; decide)
         obtain ⟨second, read1, at1⟩ := index (i := 1#usize) (by rw [len]; decide)
         simp only [read0, read1, bind_ok, same first (at0.symm ▸ List.getElem_mem _),
           same second (at1.symm ▸ List.getElem_mem _)])
      try
        (have len : args.val.length = 1 := by simpa using congrArg UScalar.val arity
         obtain ⟨arg, read0, at0⟩ := index (i := 0#usize) (by rw [len]; decide)
         simp only [read0, bind_ok, same arg (at0.symm ▸ List.getElem_mem _)])
  case Bif intrinsic _ _ =>
    cases intrinsic <;> simp only [opt.facts.prim_fact] <;> try rfl
    all_goals
      split
      · rename_i arity
        try
          (have len : args.val.length = 2 := by simpa using congrArg UScalar.val arity
           obtain ⟨first, read0, at0⟩ := index (i := 0#usize) (by rw [len]; decide)
           obtain ⟨second, read1, at1⟩ := index (i := 1#usize) (by rw [len]; decide)
           simp only [read0, read1, bind_ok, same first (at0.symm ▸ List.getElem_mem _),
             same second (at1.symm ▸ List.getElem_mem _)])
        try
          (have len : args.val.length = 1 := by simpa using congrArg UScalar.val arity
           obtain ⟨arg, read0, at0⟩ := index (i := 0#usize) (by rw [len]; decide)
           simp only [read0, bind_ok, same arg (at0.symm ▸ List.getElem_mem _)])
      · rfl

/-- The extracted transfer reads only the instruction's collected operands
and the return table. -/
theorem transfer_reads {f : ssa.SsaFunction} {lits : Slice ssa.LitNode}
    {ins : ssa.SsaInstr} {uses : alloc.vec.Vec ssa.ValId} {a b : Slice VF}
    {rets : Slice (alloc.vec.Vec VF)} {out : alloc.vec.Vec VF}
    (used : opt.ir.instr_uses ins (alloc.vec.Vec.new ssa.ValId) = ok uses)
    (same : ∀ v ∈ uses.val, getP a.val v = getP b.val v) :
    opt.facts.transfer f lits ins a rets out = opt.facts.transfer f lits ins b rets out := by
  have get (v : ssa.ValId) (reads : v ∈ uses.val) : opt.facts.get a v = opt.facts.get b v :=
    (get_eq _ _).trans ((congrArg ok (same v reads)).trans (get_eq _ _).symm)
  have single {v : ssa.ValId} (collected : (alloc.vec.Vec.new _).push v = ok uses) :=
    get v (solo_uses collected ▸ List.mem_cons_self)
  have pair {lhs rhs : ssa.ValId} (collected : (do
      let next ← (alloc.vec.Vec.new _).push lhs
      next.push rhs) = ok uses) :
      opt.facts.get a lhs = opt.facts.get b lhs ∧ opt.facts.get a rhs = opt.facts.get b rhs := by
    have shape := pair_uses collected
    exact ⟨get _ (by rw [shape]; simp), get _ (by rw [shape]; simp)⟩
  cases ins <;> try rfl
  case BoxI64 dst src => exact congrArg (fun s => s >>= _) (single used)
  case UnboxI64 dst src fail => exact congrArg (fun s => s >>= _) (single used)
  case Prim dsts op args fail =>
    have members := args_uses used
    have prim : opt.facts.prim_fact op args.deref a = opt.facts.prim_fact op args.deref b :=
      primitive_reads (fun v h => get v (by simpa only [members, deref_val] using h)) _
    simp only [opt.facts.transfer, opt.facts.transfer_loop1]
    congr 1
    funext state
    rcases state with ⟨curr, index⟩
    simp only [opt.facts.transfer_loop1.body, prim]
  all_goals
    obtain ⟨left, right⟩ := pair used
    simp only [opt.facts.transfer, left, right]

end BeamcProofs.Opt.Extracted.FactReadCongr
