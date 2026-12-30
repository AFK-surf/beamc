import BeamcProofs.Opt.EscapeInstr

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.Opt.Escape
open BeamcCore.Opt BeamcProofs.Ssa

abbrev OperandBuffer := alloc.vec.Vec ssa.ValId

abbrev InstructionCheck := Std.Usize → ssa.SsaInstr → OperandBuffer → Result (Bool × OperandBuffer)

def scanBlockBody (blk : ssa.SsaBlock) (check : InstructionCheck)
    (uses : OperandBuffer) (accepted : Bool) (i : Std.Usize) :
    Result (ControlFlow (OperandBuffer × Bool × Std.Usize) (ssa.SsaTerm × OperandBuffer × Bool)) := do
  if i < alloc.vec.Vec.len blk.instrs then
    let ins ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ssa.SsaInstr) blk.instrs i
    let (allowed, buffer) ← check i ins uses
    let next ← i + 1#usize
    ok (cont (buffer, accepted && allowed, next))
  else ok (done (blk.term, uses, accepted))

/-- The shared loop shape of the extracted readonly and reuse block scans. -/
def scanBlock (blk : ssa.SsaBlock) (v : ssa.ValId) (check : InstructionCheck)
    (uses : OperandBuffer) : Result (Bool × OperandBuffer) := do
  let body : OperandBuffer × Bool × Std.Usize →
      Result (ControlFlow (OperandBuffer × Bool × Std.Usize) (ssa.SsaTerm × OperandBuffer × Bool)) :=
    fun (scratch, flag, i) => scanBlockBody blk check scratch flag i
  let (term, buffer, accepted) ← loop body (uses, true, 0#usize)
  let cleared ← alloc.vec.Vec.resize ssa.ValId.Insts.CoreCloneClone buffer 0#usize 0#u32
  let operands ← opt.ir.term_uses term cleared
  let found ← opt.escape.has (alloc.vec.Vec.deref operands) v
  ok (accepted && (!found), operands)

theorem scan_block_sound (blk : ssa.SsaBlock) (v : ssa.ValId) (check : InstructionCheck)
    (allowed : Nat → ssa.SsaInstr → Prop)
    (hcheck : ∀ i ins input output, check i ins input = ok (true, output) → allowed i.val ins)
    (uses out : OperandBuffer) (h : scanBlock blk v check uses = ok (true, out)) :
    AbsentFromTerm blk.term v ∧ PrefixAll blk.instrs.val blk.instrs.val.length allowed := by
  unfold scanBlock at h
  rw [bind_eq_ok] at h; obtain ⟨⟨term, buffer, accepted⟩, hloop, h⟩ := h
  have hchecked : term = blk.term ∧ (accepted = true →
      PrefixAll blk.instrs.val blk.instrs.val.length allowed) := by
    refine loop_success _
      (fun (s : OperandBuffer × Bool × Std.Usize) =>
        s.2.1 = true → PrefixAll blk.instrs.val s.2.2.val allowed)
      (fun (s : ssa.SsaTerm × OperandBuffer × Bool) => s.1 = blk.term ∧
        (s.2.2 = true → PrefixAll blk.instrs.val blk.instrs.val.length allowed))
      ?_ ?_ _ _ (by simp [PrefixAll]) hloop
    · rintro ⟨scratch, flag, i⟩ next hinv hstep
      simp only at hinv
      simp only [scanBlockBody] at hstep
      split at hstep
      · rw [bind_eq_ok] at hstep; obtain ⟨ins, hins, hstep⟩ := hstep
        obtain ⟨hi, rfl⟩ := vidx_ok _ _ _ hins
        rw [bind_eq_ok] at hstep; obtain ⟨⟨good, scratch'⟩, hgood, hstep⟩ := hstep
        change Std.bind (i + 1#usize) (fun j => ok (cont (scratch', flag && good, j))) = _ at hstep
        rw [bind_eq_ok] at hstep; obtain ⟨j, hj, hstep⟩ := hstep
        simp at hstep
        subst next
        have hj := add1_ok _ _ hj
        intro hflag
        have hb : flag = true ∧ good = true := by simpa using hflag
        rw [hb.2] at hgood
        have hcurrent := hcheck _ _ _ _ hgood
        simpa only [hj] using prefix_all_succ i.val hi allowed (hinv hb.1) hcurrent
      · simp at hstep
    · rintro ⟨scratch, flag, i⟩ output hinv hdone
      simp only at hinv
      simp only [scanBlockBody] at hdone
      split at hdone
      · simp [bind_eq_ok] at hdone
      · rename_i hge
        simp at hdone
        subst output
        refine ⟨rfl, fun hflag j hj _ => ?_⟩
        have hlen : blk.instrs.val.length ≤ i.val := by simp at hge; scalar_tac
        exact hinv hflag j hj (by omega)
  change Std.bind _ _ = ok (true, out) at h
  rw [hchecked.1] at h
  rw [bind_eq_ok] at h; obtain ⟨cleared, hc, h⟩ := h
  rw [uses_buffer_empty _ _ hc] at h
  rw [bind_eq_ok] at h; obtain ⟨operands, ho, h⟩ := h
  rw [bind_eq_ok] at h; obtain ⟨found, hf, h⟩ := h
  have hb : accepted = true ∧ found = false := by
    simpa using (congrArg Prod.fst (Result.ok_injective h))
  rw [hb.2] at hf
  exact ⟨⟨operands, ho, by simpa only [deref_val] using has_false _ _ hf⟩, hchecked.2 hb.1⟩

def ReadOnlyBlock (claims : Slice witness.NoEscapeParam) (idx : ClaimIndex) (indexed : Bool)
    (live : Slice Bool) (v : ssa.ValId) (blk : ssa.SsaBlock) : Prop :=
  AbsentFromTerm blk.term v ∧
    ∀ ins ∈ blk.instrs.val, ReadOnlyInstr claims idx indexed live v ins

theorem read_only_block_sound (blk : ssa.SsaBlock) (v : ssa.ValId)
    (claims : Slice witness.NoEscapeParam) (idx : ClaimIndex) (indexed : Bool) (live : Slice Bool)
    (uses out : OperandBuffer)
    (h : opt.escape.read_only_block blk v claims idx indexed live uses = ok (true, out)) :
    ReadOnlyBlock claims idx indexed live v blk := by
  let check : InstructionCheck := fun _ ins scratch => opt.escape.read_only_instr ins v claims idx indexed live scratch
  have hscan : scanBlock blk v check uses = ok (true, out) := h
  obtain ⟨hterm, hinstr⟩ := scan_block_sound blk v check
    (fun _ => ReadOnlyInstr claims idx indexed live v)
    (fun _ ins i o h => read_only_instr_sound ins v claims idx indexed live i o h) uses out hscan
  refine ⟨hterm, fun ins hm => ?_⟩
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hm
  exact hinstr j hj hj

end BeamcProofs.Opt.Escape
