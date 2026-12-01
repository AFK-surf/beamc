import BeamcProofs.Opt.EscapeCommon
import BeamcProofs.Opt.Extracted.Dce

namespace BeamcProofs.Opt.Extracted.Gvn

open Aeneas Aeneas.Std Result ControlFlow
open BeamcCore.Opt
open BeamcProofs.Ssa (bind_eq_ok)

/-- The table's extracted equality test checks the entire key. Hash
collisions cannot make that test accept different operation signatures. -/
theorem key_equality (first second : opt.gvn.Key) :
    opt.gvn.Key.Insts.CoreCmpPartialEqKey.eq first second = ok true ↔ first = second := by
  cases first
  cases second
  simp [opt.gvn.Key.Insts.CoreCmpPartialEqKey.eq]
  split <;> simp_all
  split <;> simp_all
  split <;> simp_all
  split <;> simp_all

theorem ordered_operands_commute (left right : ssa.ValId) :
    opt.gvn.ordered left right = opt.gvn.ordered right left := by
  by_cases leftFirst : left ≤ right
  · by_cases rightFirst : right ≤ left
    · have h : left = right := le_antisymm leftFirst rightFirst
      rw [h]
    · simp [opt.gvn.ordered, leftFirst, rightFirst]
  · have rightFirst : right ≤ left := le_of_lt (lt_of_not_ge leftFirst)
    simp [opt.gvn.ordered, leftFirst, rightFirst]

theorem boxed_integer_is_not_numbered (types : Slice ssa.ValType) (dst src : ssa.ValId) :
    opt.gvn.key_of types (.BoxI64 dst src) = ok none := rfl

theorem reduction_check_is_not_numbered (types : Slice ssa.ValType) (cost : Std.U32) :
    opt.gvn.key_of types (.RedsCheck cost) = ok none := rfl

/-- A successful hash probe can select only an equal key whose definition
passes the actual segment-availability test at the instruction being
rewritten. The hash and probe order do not weaken either test. -/
theorem probe_replacement {f : ssa.SsaFunction} {seg : opt.cfg.SegCfg}
    {capacity block index initialSlot foundSlot : Std.Usize}
    {table : alloc.vec.Vec Std.U32} {entries : alloc.vec.Vec opt.gvn.Entry}
    {key : opt.gvn.Key} {value : ssa.ValId}
    (run : opt.gvn.gvn_loop2_loop0_loop0 f.id f.mod_atom f.fun_atom f.arity f.conv
      f.param_types f.ret_types f.blocks f.val_types seg capacity table entries
      block index key initialSlot none true = ok (foundSlot, some value)) :
    ∃ entry ∈ entries.val, entry.val = value ∧ entry.key = key ∧
      opt.cfg.SegCfg.available seg f (.Instr entry.block entry.idx)
        (UScalar.cast .U32 block) (UScalar.cast .U32 index) = ok true := by
  let verified (found : Option ssa.ValId) : Prop := ∀ replacement, found = some replacement →
    ∃ entry ∈ entries.val, entry.val = replacement ∧ entry.key = key ∧
      opt.cfg.SegCfg.available seg f (.Instr entry.block entry.idx)
        (UScalar.cast .U32 block) (UScalar.cast .U32 index) = ok true
  unfold opt.gvn.gvn_loop2_loop0_loop0 at run
  have checked : verified (some value) := by
    refine loop_partial _ (fun (_, found, _) => verified found)
      (fun (_, found) => verified found) ?_ _ (by simp [verified]) _ run
    rintro ⟨slot, found, probing⟩ prior
    constructor
    · intro result step
      simp only [opt.gvn.gvn_loop2_loop0_loop0.body] at step
      cases probing
      · simp at step
        subst result
        exact prior
      · simp only [↓reduceIte] at step
        rw [bind_eq_ok] at step
        obtain ⟨cell, _, step⟩ := step
        split at step
        · simp at step
        · rw [bind_eq_ok] at step
          obtain ⟨row, _, step⟩ := step
          simp only [lift, bind_ok] at step
          rw [bind_eq_ok] at step
          obtain ⟨entry, _, step⟩ := step
          rw [bind_eq_ok] at step
          obtain ⟨equal, _, step⟩ := step
          cases equal
          · simp [bind_eq_ok] at step
          · simp only [↓reduceIte] at step
            rw [bind_eq_ok] at step
            obtain ⟨available, _, step⟩ := step
            cases available <;> simp [bind_eq_ok] at step
    · intro result step
      simp only [opt.gvn.gvn_loop2_loop0_loop0.body] at step
      cases probing
      · simp at step
      · simp only [↓reduceIte] at step
        rw [bind_eq_ok] at step
        obtain ⟨cell, _, step⟩ := step
        split at step
        · simp at step
          subst result
          exact prior
        · rw [bind_eq_ok] at step
          obtain ⟨row, _, step⟩ := step
          simp only [lift, bind_ok] at step
          rw [bind_eq_ok] at step
          obtain ⟨entry, get, step⟩ := step
          rw [bind_eq_ok] at step
          obtain ⟨equal, tested, step⟩ := step
          cases equal
          · simp only [Bool.false_eq_true, ↓reduceIte, bind_eq_ok] at step
            obtain ⟨_, _, _, _, step⟩ := step
            simp at step
            subst result
            exact prior
          · simp only [↓reduceIte] at step
            rw [bind_eq_ok] at step
            obtain ⟨available, dom, step⟩ := step
            cases available
            · simp only [Bool.false_eq_true, ↓reduceIte, bind_eq_ok] at step
              obtain ⟨_, _, _, _, step⟩ := step
              simp at step
              subst result
              exact prior
            · simp at step
              subst result
              intro replacement same
              have equalValue := Option.some.inj same
              obtain ⟨inside, atEntry⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ get
              exact ⟨entry, atEntry ▸ List.getElem_mem inside, equalValue,
                (key_equality _ _).mp tested, dom⟩
  exact checked value rfl

/-- A successful GVN run replaces only the selected function slot. Exports
and the program's linked metadata are preserved. -/
theorem gvn_program_frame {p q : ssa.SsaProgram} {fi : Std.Usize} {removed : Std.U32}
    (run : opt.gvn.gvn p fi = ok (removed, q)) :
    ∃ updated : ssa.SsaFunction, q = { p with functions := p.functions.set fi updated } := by
  unfold opt.gvn.gvn at run
  rw [bind_eq_ok] at run
  obtain ⟨⟨f, put⟩, read, run⟩ := run
  obtain ⟨_, _, rfl⟩ := BeamcProofs.Opt.Escape.vidx_mut_ok _ _ _ _ read
  change Std.bind (opt.cfg.rpo f) _ = _ at run
  rw [bind_eq_ok] at run
  obtain ⟨rpo, _, run⟩ := run
  change Std.bind (opt.cfg.build_seg f) _ = _ at run
  rw [bind_eq_ok] at run
  obtain ⟨seg, _, run⟩ := run
  change Std.bind (opt.gvn.gvn_loop0 f 0#usize 0#usize) _ = _ at run
  rw [bind_eq_ok] at run
  obtain ⟨⟨id, modAtom, funAtom, arity, conv, params, rets, blocks, types, total⟩, _, run⟩ := run
  change Std.bind (opt.gvn.gvn_loop1 16#usize total) _ = _ at run
  rw [bind_eq_ok] at run
  obtain ⟨capacity, _, run⟩ := run
  change Std.bind (alloc.vec.Vec.resize core.clone.CloneU32
    (alloc.vec.Vec.new Std.U32) capacity 0#u32) _ = _ at run
  rw [bind_eq_ok] at run
  obtain ⟨table, _, run⟩ := run
  change Std.bind (opt.rewrite.identity_subst types.len) _ = _ at run
  rw [bind_eq_ok] at run
  obtain ⟨subst, _, run⟩ := run
  change Std.bind (alloc.vec.Vec.resize (core.clone.CloneallocvecVec core.clone.CloneBool)
    (alloc.vec.Vec.new (alloc.vec.Vec Bool)) blocks.len (alloc.vec.Vec.new Bool)) _ = _ at run
  rw [bind_eq_ok] at run
  obtain ⟨gone, _, run⟩ := run
  change Std.bind (opt.gvn.gvn_loop2 id modAtom funAtom arity conv params rets blocks types
    rpo seg capacity table (alloc.vec.Vec.new _) subst 0#u32 gone 0#usize) _ = _ at run
  rw [bind_eq_ok] at run
  obtain ⟨⟨substituted, subst', count, gone'⟩, _, run⟩ := run
  change Std.bind (opt.gvn.gvn_loop3 substituted gone' 0#usize) _ = _ at run
  rw [bind_eq_ok] at run
  obtain ⟨compacted, _, run⟩ := run
  change Std.bind (lift subst'.deref_mut) _ = _ at run
  generalize subst'.deref_mut = dereferenced at run
  obtain ⟨slice, _⟩ := dereferenced
  simp only [lift, bind_ok] at run
  change Std.bind (opt.rewrite.apply_subst
    ⟨id, modAtom, funAtom, arity, conv, params, rets, compacted, types⟩ slice) _ = _ at run
  rw [bind_eq_ok] at run
  obtain ⟨⟨updated, _⟩, _, run⟩ := run
  exact ⟨updated, (congrArg Prod.snd (Result.ok_injective run)).symm⟩

theorem gvn_preserves_other_functions {p q : ssa.SsaProgram} {fi : Std.Usize} {removed : Std.U32}
    (run : opt.gvn.gvn p fi = ok (removed, q)) {index : Nat} (other : fi.val ≠ index) :
    q.functions.val[index]? = p.functions.val[index]? := by
  obtain ⟨f, rfl⟩ := gvn_program_frame run
  simp only [alloc.vec.Vec.set_val_eq, List.getElem?_set_ne other]

end BeamcProofs.Opt.Extracted.Gvn
