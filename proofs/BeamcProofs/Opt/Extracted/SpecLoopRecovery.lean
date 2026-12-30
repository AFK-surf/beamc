import BeamcProofs.Opt.Extracted.DualAbi
import BeamcProofs.Opt.Extracted.SpecretLayout

namespace BeamcProofs.Opt.Extracted.SpecLoop

open Aeneas Aeneas.Std Result ControlFlow BeamcCore.Opt
open BeamcProofs.Ssa (add1_ok bind_eq_ok push_ok sidx_ok)
open Specret (Blocks Functions Instructions Values read_row)
open MergeBlocks (clone_vals)

theorem append_values {front out : Values} {suffix : Slice ssa.ValId}
    (run : opt.spec.append front suffix = ok out) : out.val = front.val ++ suffix.val := by
  unfold opt.spec.append opt.spec.append_loop at run
  refine loop_partial _ (fun (dst, i) =>
      i.val ≤ suffix.val.length ∧ dst.val = front.val ++ suffix.val.take i.val)
    (fun dst => dst.val = front.val ++ suffix.val) ?_ _ ⟨Nat.zero_le _, by simp⟩ _ run
  rintro ⟨dst, i⟩ ⟨within, prior⟩
  constructor
  · intro result stop
    simp only [opt.spec.append_loop.body] at stop
    split at stop
    · simp [bind_eq_ok] at stop
    · rename_i outside
      cases Result.ok_injective stop
      have complete : suffix.val.length ≤ i.val := by simpa using outside
      simpa only [List.take_of_length_le complete] using prior
  · rintro ⟨next, j⟩ step
    simp only [opt.spec.append_loop.body] at step
    split at step
    · obtain ⟨value, read, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨inside, rfl⟩ := sidx_ok _ _ _ read
      obtain ⟨_, appended, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, inc, step⟩ := (bind_eq_ok _ _ _).mp step
      cases Result.ok_injective step
      have nextIndex := add1_ok _ _ inc
      refine ⟨by omega, ?_⟩
      rw [push_ok _ _ _ appended, prior, nextIndex, List.take_succ_eq_append_getElem inside, List.append_assoc]
    · cases Result.ok_injective step

/-- Recovery reads the header's original argument positions. Speculated
positions are boxed from their header shadows, in header parameter order. -/
inductive ResumeArgument (speculated : opt.util.BitSet) (shadow : Values) (source : ssa.ValId) :
    List ssa.SsaInstr → ssa.ValId → Prop where
  | direct : opt.util.BitSet.contains speculated (UScalar.cast .Usize source) = ok false →
      ResumeArgument speculated shadow source [] source
  | boxed {raw boxed : ssa.ValId} : opt.util.BitSet.contains speculated (UScalar.cast .Usize source) = ok true →
      shadow.val[(UScalar.cast .Usize source).val]? = some raw →
      ResumeArgument speculated shadow source [.BoxI64 boxed raw] boxed

private theorem resume_step {fi i j : Usize} {speculated : opt.util.BitSet} {params shadow args args' : Values}
    {f g : ssa.SsaFunction} {facts updated : opt.facts.Facts} {code code' : Instructions}
    (run : opt.spec.spec_one_loop14.body fi speculated params shadow facts i f code args =
      ok (.cont (updated, j, g, code', args'))) :
    j.val = i.val + 1 ∧ ∃ src emitted arg, params.val[i.val]? = some src ∧
      ResumeArgument speculated shadow src emitted arg ∧ code'.val = code.val ++ emitted ∧
      args'.val = args.val ++ [arg] := by
  simp only [opt.spec.spec_one_loop14.body, lift, bind_ok] at run
  split at run
  · obtain ⟨src, read, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨member, classified, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨⟨_, _, _, _⟩, built, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, inc, run⟩ := (bind_eq_ok _ _ _).mp run
    cases Result.ok_injective run
    refine ⟨add1_ok _ _ inc, src, ?_⟩
    cases member
    · simp only [Bool.false_eq_true, ↓reduceIte] at built
      obtain ⟨_, pushed, built⟩ := (bind_eq_ok _ _ _).mp built
      cases Result.ok_injective built
      exact ⟨[], src, read_row read, .direct classified, List.append_nil _ |>.symm, push_ok _ _ _ pushed⟩
    · simp only [↓reduceIte] at built
      obtain ⟨⟨boxed, _, _⟩, _, built⟩ := (bind_eq_ok _ _ _).mp built
      obtain ⟨_, source, built⟩ := (bind_eq_ok _ _ _).mp built
      obtain ⟨_, append, built⟩ := (bind_eq_ok _ _ _).mp built
      obtain ⟨_, pushed, built⟩ := (bind_eq_ok _ _ _).mp built
      cases Result.ok_injective built
      exact ⟨_, boxed, read_row read, .boxed classified (read_row source), push_ok _ _ _ append, push_ok _ _ _ pushed⟩
  · cases Result.ok_injective run

inductive ResumeArguments (speculated : opt.util.BitSet) (params shadow : Values) :
    Nat → List ssa.SsaInstr → List ssa.ValId → Prop where
  | initial : ResumeArguments speculated params shadow 0 [] []
  | advance {i src emitted arg code args} : ResumeArguments speculated params shadow i code args →
      params.val[i]? = some src → ResumeArgument speculated shadow src emitted arg →
      ResumeArguments speculated params shadow (i + 1) (code ++ emitted) (args ++ [arg])

theorem recovery_arguments {fi i cap : Usize} {speculated : opt.util.BitSet} {params shadow args : Values}
    {f g : ssa.SsaFunction} {facts updated : opt.facts.Facts} {code : Instructions}
    (run : opt.spec.spec_one_loop14 fi facts speculated params 0#usize f shadow (alloc.vec.Vec.new ssa.SsaInstr)
      (alloc.vec.Vec.with_capacity ssa.ValId cap) = ok (updated, i, g, code, args)) :
    ResumeArguments speculated params shadow params.val.length code.val args.val := by
  unfold opt.spec.spec_one_loop14 at run
  refine loop_partial _ (fun (_, index, _, code, args) => index.val ≤ params.val.length ∧
      ResumeArguments speculated params shadow index.val code.val args.val)
    (fun (_, _, _, code, args) => ResumeArguments speculated params shadow params.val.length code.val args.val)
    ?_ _ ⟨Nat.zero_le _, .initial⟩ _ run
  rintro ⟨_, index, _, _, _⟩ ⟨within, prior⟩
  constructor
  · intro out stop
    simp only [opt.spec.spec_one_loop14.body, lift, bind_ok] at stop
    split at stop
    · simp [bind_eq_ok] at stop
    · rename_i outside
      cases Result.ok_injective stop
      have completed : index.val = params.val.length := le_antisymm within (by simpa using outside)
      exact completed ▸ prior
  · rintro ⟨_, next, _, _, _⟩ step
    obtain ⟨moved, src, _, _, selected, shape, appended, written⟩ := resume_step step
    have inside : index.val < params.val.length := by
      by_contra! outside
      have done : ¬ index < params.len := by simpa using outside
      simp [opt.spec.spec_one_loop14.body, done] at step
    refine ⟨by omega, ?_⟩
    rw [moved, appended, written]
    exact .advance prior selected shape

def resumeTail (worker : Usize) (label : ssa.BlockId) (code : Instructions) (args : Values) : ssa.SsaBlock :=
  ⟨label, alloc.vec.Vec.new ssa.ValId, code, .TailCallDirect (UScalar.cast .U32 worker) args⟩

/-- The preheader failure uses the original entry arguments. Iteration
failure uses the just-boxed header state. Both append the same live-ins. -/
theorem recovery_rows {worker : Usize} {deopt fail : ssa.BlockId} {old middle out : Blocks}
    {code : Instructions} {iteration entry iterationArgs entryArgs : Values} {outer : Slice ssa.ValId}
    (appendedIteration : opt.spec.append iteration outer = ok iterationArgs)
    (appendedEntry : opt.spec.append entry outer = ok entryArgs)
    (pushedDeopt : alloc.vec.Vec.push old (resumeTail worker deopt code iterationArgs) = ok middle)
    (pushedFailure : alloc.vec.Vec.push middle (resumeTail worker fail (alloc.vec.Vec.new ssa.SsaInstr) entryArgs) = ok out) :
    out.val = old.val ++ [resumeTail worker deopt code iterationArgs,
      resumeTail worker fail (alloc.vec.Vec.new ssa.SsaInstr) entryArgs] ∧
      iterationArgs.val = iteration.val ++ outer.val ∧ entryArgs.val = entry.val ++ outer.val := by
  refine ⟨?_, append_values appendedIteration, append_values appendedEntry⟩
  rw [push_ok _ _ _ pushedFailure, push_ok _ _ _ pushedDeopt, List.append_assoc]
  rfl

end BeamcProofs.Opt.Extracted.SpecLoop
