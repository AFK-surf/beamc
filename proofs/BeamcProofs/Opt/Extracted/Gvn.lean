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

/-- The key component that records whether a checked arithmetic
instruction has an overflow exit: `1` with an exit, `0` without. -/
def exitCode (exit : Option ssa.BlockId) : Std.U64 :=
  if exit.isSome then 1#u64 else 0#u64

@[simp] theorem exit_code_eq (exit : Option ssa.BlockId) :
    opt.gvn.exit_code exit = ok (exitCode exit) := by
  cases exit <;> rfl

theorem exitCode_inj {first second : Option ssa.BlockId}
    (same : exitCode first = exitCode second) : first.isSome = second.isSome := by
  have values := congrArg UScalar.val same
  cases first <;> cases second <;> simp_all [exitCode]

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

/-- Every key returned by the production pass records the type of its result. -/
theorem key_type_matches_destination {types : Slice ssa.ValType} {instr : ssa.SsaInstr}
    {key : opt.gvn.Key} {dst : ssa.ValId}
    (numbered : opt.gvn.key_of types instr = ok (some (key, dst))) :
    ∃ ty, types.val[dst.val]? = some ty ∧ opt.gvn.ty_code ty = ok key.ty := by
  have checked : opt.gvn.tc types dst = ok key.ty := by
    cases instr <;> simp only [opt.gvn.key_of, exit_code_eq, lift, bind_ok, bind_eq_ok] at numbered
    case Prim dsts po args fail1 =>
      cases po <;> dsimp only at numbered
      all_goals
        first
        | have impossible : (none : Option (opt.gvn.Key × ssa.ValId)) = some (key, dst) :=
            Result.ok_injective numbered
          cases impossible
        | (cases fail1
           · dsimp only at numbered
             split at numbered
             · split at numbered
               · rw [bind_eq_ok] at numbered
                 obtain ⟨vi, _, numbered⟩ := numbered
                 rw [bind_eq_ok] at numbered
                 obtain ⟨i3, read, numbered⟩ := numbered
                 rw [bind_eq_ok] at numbered
                 obtain ⟨_, _, numbered⟩ := numbered
                 try simp only [lift, bind_ok, bind_eq_ok] at numbered
                 first
                 | (obtain ⟨_, _, packed⟩ := numbered
                    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (Result.ok_injective packed))
                    exact read)
                 | (obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (Result.ok_injective numbered))
                    exact read)
               · cases Result.ok_injective numbered
             · cases Result.ok_injective numbered
           · dsimp only at numbered
             cases Result.ok_injective numbered)
        | (split at numbered
           · split at numbered
             · rw [bind_eq_ok] at numbered
               obtain ⟨vi, _, numbered⟩ := numbered
               rw [bind_eq_ok] at numbered
               obtain ⟨i3, read, numbered⟩ := numbered
               rw [bind_eq_ok] at numbered
               obtain ⟨_, _, numbered⟩ := numbered
               try simp only [lift, exit_code_eq, bind_ok] at numbered
               obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (Result.ok_injective numbered))
               exact read
             · cases Result.ok_injective numbered
           · cases Result.ok_injective numbered)
    all_goals
      first
      | have impossible : (none : Option (opt.gvn.Key × ssa.ValId)) = some (key, dst) :=
          Result.ok_injective numbered
        cases impossible
      | obtain ⟨ty, read, packed⟩ := numbered
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (Result.ok_injective packed))
        exact read
      | obtain ⟨⟨left, right⟩, _, packed⟩ := numbered
        change Std.bind _ _ = _ at packed
        rw [bind_eq_ok] at packed
        obtain ⟨ty, read, packed⟩ := packed
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (Result.ok_injective packed))
        exact read
  simp only [opt.gvn.tc, lift, bind_ok, bind_eq_ok] at checked
  obtain ⟨ty, read, code⟩ := checked
  refine ⟨ty, ?_, code⟩
  unfold Slice.index_usize at read
  split at read
  · simp at read
  · rename_i found atIndex
    cases Result.ok_injective read
    simpa using atIndex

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
  change Std.bind _ _ = ok (removed, q) at run
  rw [bind_eq_ok] at run
  obtain ⟨⟨_, f2⟩, _, run⟩ := run
  exact ⟨f2, (congrArg Prod.snd (Result.ok_injective run)).symm⟩

theorem gvn_preserves_other_functions {p q : ssa.SsaProgram} {fi : Std.Usize} {removed : Std.U32}
    (run : opt.gvn.gvn p fi = ok (removed, q)) {index : Nat} (other : fi.val ≠ index) :
    q.functions.val[index]? = p.functions.val[index]? := by
  obtain ⟨f, rfl⟩ := gvn_program_frame run
  simp only [alloc.vec.Vec.set_val_eq, List.getElem?_set_ne other]

end BeamcProofs.Opt.Extracted.Gvn
