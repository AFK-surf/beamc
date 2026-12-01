import BeamcProofs.Opt.EscapeBlock

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.Opt.Escape
open BeamcCore.Opt BeamcProofs.Ssa

def ReadOnlyFunction (claims : Slice witness.NoEscapeParam) (idx : ClaimIndex) (indexed : Bool)
    (live : Slice Bool) (v : ssa.ValId) (f : ssa.SsaFunction) : Prop :=
  ∀ blk ∈ f.blocks.val, ReadOnlyBlock claims idx indexed live v blk

abbrev BlockCheck := Std.Usize → ssa.SsaBlock → OperandBuffer → Result (Bool × OperandBuffer)

def scanFunctionBody (f : ssa.SsaFunction) (check : BlockCheck)
    (accepted : Bool) (uses : OperandBuffer) (b : Std.Usize) :
    Result (ControlFlow (Bool × OperandBuffer × Std.Usize) Bool) := do
  if b < alloc.vec.Vec.len f.blocks then
    let blk ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ssa.SsaBlock) f.blocks b
    let (allowed, scratch) ← check b blk uses
    let next ← b + 1#usize
    ok (cont (accepted && allowed, scratch, next))
  else ok (done accepted)

def scanFunction (f : ssa.SsaFunction) (check : BlockCheck) : Result Bool :=
  let body : Bool × OperandBuffer × Std.Usize →
      Result (ControlFlow (Bool × OperandBuffer × Std.Usize) Bool) :=
    fun (flag, uses, b) => scanFunctionBody f check flag uses b
  loop body (true, alloc.vec.Vec.new ssa.ValId, 0#usize)

theorem scan_function_sound (f : ssa.SsaFunction) (check : BlockCheck)
    (allowed : Nat → ssa.SsaBlock → Prop)
    (hcheck : ∀ b blk uses out, check b blk uses = ok (true, out) → allowed b.val blk)
    (h : scanFunction f check = ok true) : PrefixAll f.blocks.val f.blocks.val.length allowed := by
  unfold scanFunction at h
  refine loop_success _ (fun (s : Bool × OperandBuffer × Std.Usize) =>
      s.1 = true → PrefixAll f.blocks.val s.2.2.val allowed)
    (fun b => b = true → PrefixAll f.blocks.val f.blocks.val.length allowed)
    ?_ ?_ _ true (by simp [PrefixAll]) h rfl
  · rintro ⟨flag, scratch, k⟩ next hinv hstep
    simp only at hinv
    simp only [scanFunctionBody] at hstep
    split at hstep
    · rw [bind_eq_ok] at hstep; obtain ⟨blk, hblk, hstep⟩ := hstep
      obtain ⟨hk, rfl⟩ := vidx_ok _ _ _ hblk
      rw [bind_eq_ok] at hstep; obtain ⟨⟨good, scratch'⟩, hgood, hstep⟩ := hstep
      change Std.bind (k + 1#usize) (fun j => ok (cont (flag && good, scratch', j))) = _ at hstep
      rw [bind_eq_ok] at hstep; obtain ⟨k', hk', hstep⟩ := hstep
      simp at hstep
      subst next
      have hk' := add1_ok _ _ hk'
      intro hnew
      have hb : flag = true ∧ good = true := by simpa using hnew
      rw [hb.2] at hgood
      have hcurrent := hcheck _ _ _ _ hgood
      simpa only [hk'] using prefix_all_succ k.val hk allowed (hinv hb.1) hcurrent
    · simp at hstep
  · rintro ⟨flag, scratch, k⟩ b hinv hdone
    simp only at hinv
    simp only [scanFunctionBody] at hdone
    split at hdone
    · simp [bind_eq_ok] at hdone
    · rename_i hge
      simp at hdone
      subst b
      intro htrue j hj _
      have hlen : f.blocks.val.length ≤ k.val := by simp at hge; scalar_tac
      exact hinv htrue j hj (by omega)

private theorem read_only_uses_with_sound (f : ssa.SsaFunction) (v : ssa.ValId)
    (claims : Slice witness.NoEscapeParam) (idx : ClaimIndex) (indexed : Bool) (live : Slice Bool)
    (h : opt.escape.read_only_uses_with f v claims idx indexed live = ok true) :
    ReadOnlyFunction claims idx indexed live v f := by
  let check : BlockCheck := fun _ blk uses => opt.escape.read_only_block blk v claims idx indexed live uses
  have hscan : scanFunction f check = ok true := h
  have hblocks := scan_function_sound f check (fun _ => ReadOnlyBlock claims idx indexed live v)
    (fun _ blk i o h => read_only_block_sound blk v claims idx indexed live i o h) hscan
  intro blk hm
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hm
  exact hblocks j hj hj

/-- A successful readonly scan excludes all non-read operands, except direct-call arguments
whose function and argument position have a live no-escape claim. -/
theorem read_only_uses_sound (f : ssa.SsaFunction) (v : ssa.ValId)
    (claims : Slice witness.NoEscapeParam) (live : Slice Bool)
    (h : opt.escape.read_only_uses f v claims live = ok true) :
    ReadOnlyFunction claims (alloc.vec.Vec.new _) false live v f := by
  exact read_only_uses_with_sound f v claims _ false live h

/-- A successful indexed scan has the same use restriction with the indexed lookup. -/
theorem read_only_uses_idx_sound (f : ssa.SsaFunction) (v : ssa.ValId)
    (idx : ClaimIndex) (live : Slice Bool)
    (h : opt.escape.read_only_uses_idx f v idx live = ok true) :
    ReadOnlyFunction (Array.to_slice (Std.Array.empty witness.NoEscapeParam)) idx true live v f := by
  unfold opt.escape.read_only_uses_idx at h
  simp only [lift, bind_ok] at h
  exact read_only_uses_with_sound f v _ idx true live h

end BeamcProofs.Opt.Escape
