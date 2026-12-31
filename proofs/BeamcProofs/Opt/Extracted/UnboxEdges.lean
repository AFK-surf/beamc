import BeamcProofs.Opt.Extracted.UnboxProduction

namespace BeamcProofs.Opt.Extracted.Unbox

open Aeneas Aeneas.Std Result ControlFlow BeamcCore.Opt
open BeamcProofs.Ssa (add1_ok bind_eq_ok cast_usize push_ok sidx_ok)
open Specret (Values read_row open_row written_row)

private theorem slice_at {α : Type} {s : Slice α} {i : Usize} {value : α}
    (read : Slice.index_usize s i = ok value) : s.val[i.val]? = some value := by
  obtain ⟨inside, rfl⟩ := sidx_ok _ _ _ read
  exact List.getElem?_eq_getElem inside

inductive Argument (mask : Slice Bool) (shadow : Slice ssa.ValId) (position : Nat) (old : ssa.ValId) :
    ssa.ValId → Prop where
  | keep : mask.val[position]? ≠ some true → Argument mask shadow position old old
  | raw {value} : mask.val[position]? = some true → shadow.val[old.val]? = some value →
      Argument mask shadow position old value

inductive Arguments (mask : Slice Bool) (shadow args : Slice ssa.ValId) : Nat → List ssa.ValId → Prop where
  | initial : Arguments mask shadow args 0 []
  | append {i out old value} : Arguments mask shadow args i out → args.val[i]? = some old →
      Argument mask shadow i old value → Arguments mask shadow args (i + 1) (out ++ [value])

private theorem remap_argument {mask : Slice Bool} {args shadow : Slice ssa.ValId}
    {before after : Values} {i j : Usize}
    (run : opt.unbox.remap_args_loop.body mask args shadow before i = ok (.cont (after, j))) :
    j.val = i.val + 1 ∧ ∃ old value, args.val[i.val]? = some old ∧
      Argument mask shadow i.val old value ∧ after.val = before.val ++ [value] := by
  simp only [opt.unbox.remap_args_loop.body, lift, bind_ok] at run
  split at run
  · obtain ⟨_, edit, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, inc, run⟩ := (bind_eq_ok _ _ _).mp run
    cases Result.ok_injective run
    refine ⟨add1_ok _ _ inc, ?_⟩
    split at edit
    · obtain ⟨flag, read, edit⟩ := (bind_eq_ok _ _ _).mp edit
      cases flag <;> simp only [Bool.false_eq_true, ↓reduceIte] at edit
      · obtain ⟨old, original, edit⟩ := (bind_eq_ok _ _ _).mp edit
        refine ⟨old, old, slice_at original, .keep ?_, push_ok _ _ _ edit⟩
        rw [slice_at read]
        decide
      · obtain ⟨old, original, edit⟩ := (bind_eq_ok _ _ _).mp edit
        obtain ⟨raw, shadowRead, edit⟩ := (bind_eq_ok _ _ _).mp edit
        exact ⟨old, raw, slice_at original, .raw (slice_at read) (by simpa only [cast_usize] using slice_at shadowRead),
          push_ok _ _ _ edit⟩
    · rename_i outside
      obtain ⟨old, original, edit⟩ := (bind_eq_ok _ _ _).mp edit
      refine ⟨old, old, slice_at original, .keep ?_, push_ok _ _ _ edit⟩
      intro found
      have inside := (List.getElem?_eq_some_iff.mp found).1
      exact outside (by simpa using inside)
  · cases Result.ok_injective run

/-- Remapping is positional, and touches only slots selected by the
destination block's mask. The loop walks the real original arguments. -/
theorem remap_arguments {mask : Slice Bool} {args shadow : Slice ssa.ValId} {out : Values}
    (run : opt.unbox.remap_args mask args shadow = ok out) :
    Arguments mask shadow args args.val.length out.val := by
  unfold opt.unbox.remap_args opt.unbox.remap_args_loop at run
  refine loop_partial _ (fun (out, i) => i.val ≤ args.val.length ∧ Arguments mask shadow args i.val out.val)
    (fun out => Arguments mask shadow args args.val.length out.val) ?_ _ ⟨Nat.zero_le _, .initial⟩ _ run
  rintro ⟨cur, i⟩ ⟨within, prior⟩
  constructor
  · intro out stop
    simp only [opt.unbox.remap_args_loop.body, lift, bind_ok] at stop
    split at stop
    · simp [bind_eq_ok] at stop
    · rename_i outside
      cases Result.ok_injective stop
      have complete : i.val = args.val.length := le_antisymm within (by simpa using outside)
      exact complete ▸ prior
  · rintro ⟨next, j⟩ step
    obtain ⟨inc, old, _, read, replacement, extended⟩ := remap_argument step
    have inside := (List.getElem?_eq_some_iff.mp read).1
    refine ⟨by omega, ?_⟩
    rw [inc, extended]
    exact .append prior read replacement

theorem Arguments.length {mask : Slice Bool} {args shadow : Slice ssa.ValId} {n : Nat} {out : List ssa.ValId}
    (run : Arguments mask shadow args n out) : out.length = n := by
  induction run with
  | initial => rfl
  | append _ _ _ ih => simp [ih]

inductive Arm (masks : Slice (alloc.vec.Vec Bool)) (shadow : Slice ssa.ValId)
    (term : ssa.SsaTerm) (arm : U32) (target : ssa.BlockId) : ssa.SsaTerm → Prop where
  | noArgs {put} : opt.ir.arm_args_mut term arm = ok (none, put) → Arm masks shadow term arm target (put none)
  | withArgs {put args replacement mask} :
      opt.ir.arm_args_mut term arm = ok (some args, put) → masks.val[target.val]? = some mask →
      Arguments mask.deref shadow args.deref args.val.length replacement.val →
      Arm masks shadow term arm target (put (some replacement))

private theorem remap_arm {masks : Slice (alloc.vec.Vec Bool)} {shadow : Slice ssa.ValId}
    {arms : alloc.vec.Vec (U32 × ssa.BlockId)} {before after : ssa.SsaTerm} {i j : Usize}
    (run : opt.unbox.remap_terminator_loop.body masks shadow arms before i = ok (.cont (after, j))) :
    j.val = i.val + 1 ∧ ∃ arm dest, arms.val[i.val]? = some (arm, dest) ∧ Arm masks shadow before arm dest after := by
  simp only [opt.unbox.remap_terminator_loop.body, lift, bind_ok] at run
  split at run
  · obtain ⟨⟨arm, dest⟩, atArm, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨⟨args, _⟩, opened, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, replacement, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, inc, run⟩ := (bind_eq_ok _ _ _).mp run
    cases Result.ok_injective run
    refine ⟨add1_ok _ _ inc, arm, dest, read_row atArm, ?_⟩
    cases args with
    | none =>
      cases Result.ok_injective replacement
      exact .noArgs opened
    | some args =>
      obtain ⟨mask, selected, replacement⟩ := (bind_eq_ok _ _ _).mp replacement
      obtain ⟨values, remapped, replacement⟩ := (bind_eq_ok _ _ _).mp replacement
      cases Result.ok_injective replacement
      exact .withArgs opened (by simpa only [cast_usize] using slice_at selected)
        (by simpa only [BeamcProofs.Ssa.deref_val] using remap_arguments remapped)
  · cases Result.ok_injective run

inductive Arms (masks : Slice (alloc.vec.Vec Bool)) (shadow : Slice ssa.ValId)
    (arms : alloc.vec.Vec (U32 × ssa.BlockId)) (term : ssa.SsaTerm) : Nat → ssa.SsaTerm → Prop where
  | initial : Arms masks shadow arms term 0 term
  | advance {i before after arm dest} : Arms masks shadow arms term i before →
      arms.val[i]? = some (arm, dest) → Arm masks shadow before arm dest after →
      Arms masks shadow arms term (i + 1) after

theorem remap_terminator {masks : Slice (alloc.vec.Vec Bool)} {shadow : Slice ssa.ValId}
    {before after : ssa.SsaTerm}
    (run : opt.unbox.remap_terminator before masks shadow = ok after) :
    ∃ arms, opt.ir.term_arms before (alloc.vec.Vec.new (U32 × ssa.BlockId)) = ok arms ∧
      Arms masks shadow arms before arms.val.length after := by
  simp only [opt.unbox.remap_terminator] at run
  obtain ⟨arms, enumerated, run⟩ := (bind_eq_ok _ _ _).mp run
  refine ⟨arms, enumerated, ?_⟩
  unfold opt.unbox.remap_terminator_loop at run
  refine loop_partial _ (fun (term, i) => i.val ≤ arms.val.length ∧ Arms masks shadow arms before i.val term)
    (fun term => Arms masks shadow arms before arms.val.length term) ?_ _ ⟨Nat.zero_le _, .initial⟩ _ run
  rintro ⟨cur, i⟩ ⟨within, prior⟩
  constructor
  · intro out stop
    simp only [opt.unbox.remap_terminator_loop.body, lift, bind_ok] at stop
    split at stop
    · simp [bind_eq_ok] at stop
    · rename_i outside
      cases Result.ok_injective stop
      have complete : i.val = arms.val.length := le_antisymm within (by simpa using outside)
      exact complete ▸ prior
  · rintro ⟨next, j⟩ step
    obtain ⟨inc, _, _, read, edit⟩ := remap_arm step
    have inside := (List.getElem?_eq_some_iff.mp read).1
    exact ⟨by omega, inc.symm ▸ .advance prior read edit⟩

end BeamcProofs.Opt.Extracted.Unbox
