import BeamcProofs.Opt.FullPassSound.Fold.PeepholeFresh

namespace BeamcProofs.Opt.FullPassSound.Fold

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open BeamcProofs.Ssa (bind_eq_ok push_ok)

private def noIntegerOperand : opt.fold.Origin → Prop
  | .Boxed _ | .SmallTerm _ => False
  | _ => True

/-- The production conversion either reuses an already boxed raw register,
appends exactly one real constant at an allocated raw slot, or refuses. -/
inductive PeepholeIntegerOperand (f : ssa.SsaFunction) (facts : opt.facts.Facts) (fi : Usize)
    (origins : alloc.vec.Vec opt.fold.Origin) (out : alloc.vec.Vec ssa.SsaInstr) (src : ssa.ValId) :
    Option ssa.ValId → ssa.SsaFunction → opt.facts.Facts →
      alloc.vec.Vec opt.fold.Origin → alloc.vec.Vec ssa.SsaInstr → Prop where
  | boxed {raw : ssa.ValId} :
      opt.fold.origin origins.deref src = ok (.Boxed raw) →
      PeepholeIntegerOperand f facts fi origins out src (some raw) f facts origins out
  | constant {value : I64} {raw : ssa.ValId} {updated : ssa.SsaFunction} {learned : opt.facts.Facts}
      {recorded : alloc.vec.Vec opt.fold.Origin} {emitted : alloc.vec.Vec ssa.SsaInstr} :
      opt.fold.origin origins.deref src = ok (.SmallTerm value) →
      opt.rewrite.new_val f facts fi .I64 (.SmallInt value value) = ok (raw, updated, learned) →
      emitted.val = out.val ++ [.ConstSmall raw value] →
      opt.fold.set_origin origins raw .Unknown = ok recorded →
      PeepholeIntegerOperand f facts fi origins out src (some raw) updated learned recorded emitted
  | unavailable {known : opt.fold.Origin} :
      opt.fold.origin origins.deref src = ok known →
      noIntegerOperand known →
      PeepholeIntegerOperand f facts fi origins out src none f facts origins out

theorem peephole_integer_operand {f updated : ssa.SsaFunction} {facts learned : opt.facts.Facts}
    {fi : Usize} {origins recorded : alloc.vec.Vec opt.fold.Origin}
    {out emitted : alloc.vec.Vec ssa.SsaInstr} {src : ssa.ValId} {raw : Option ssa.ValId}
    (run : opt.fold.int_operand f facts fi origins out src = ok (raw, updated, learned, recorded, emitted)) :
    PeepholeIntegerOperand f facts fi origins out src raw updated learned recorded emitted := by
  unfold opt.fold.int_operand at run
  rw [bind_eq_ok] at run
  obtain ⟨origin, found, run⟩ := run
  cases origin <;> try (cases Result.ok_injective run; exact .unavailable found trivial)
  case Boxed raw =>
    cases Result.ok_injective run
    exact .boxed found
  case SmallTerm value =>
    change Std.bind (opt.rewrite.new_val f facts fi .I64 (.SmallInt value value)) _ = _ at run
    rw [bind_eq_ok] at run
    obtain ⟨⟨temp, nextFn, nextFacts⟩, allocated, run⟩ := run
    change Std.bind (alloc.vec.Vec.push out (.ConstSmall temp value)) _ = _ at run
    rw [bind_eq_ok] at run
    obtain ⟨nextOutput, pushed, run⟩ := run
    rw [bind_eq_ok] at run
    obtain ⟨nextOrigins, stored, run⟩ := run
    cases Result.ok_injective run
    exact .constant found allocated (push_ok _ _ _ pushed) stored

theorem PeepholeIntegerOperand.function_fields {f updated : ssa.SsaFunction} {facts learned : opt.facts.Facts}
    {fi : Usize} {origins recorded : alloc.vec.Vec opt.fold.Origin}
    {out emitted : alloc.vec.Vec ssa.SsaInstr} {src : ssa.ValId} {raw : Option ssa.ValId}
    (run : PeepholeIntegerOperand f facts fi origins out src raw updated learned recorded emitted) :
    { updated with val_types := f.val_types } = f ∧
      ∃ appended, emitted.val = out.val ++ appended ∧ appended.length ≤ 1 := by
  cases run with
  | boxed => exact ⟨rfl, [], by simp⟩
  | unavailable => exact ⟨rfl, [], by simp⟩
  | constant _ allocated pushed _ =>
    exact ⟨(new_value_shape allocated).2.2.1, _, pushed, Nat.le_refl _⟩

end BeamcProofs.Opt.FullPassSound.Fold
