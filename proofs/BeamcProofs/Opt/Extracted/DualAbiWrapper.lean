import BeamcProofs.Opt.Extracted.DualAbiValues
import BeamcProofs.Opt.Extracted.SpecretLayout

namespace BeamcProofs.Opt.Extracted.DualAbi

open Aeneas Aeneas.Std Result ControlFlow BeamcCore.Opt
open BeamcProofs.Ssa (add1_ok bind_eq_ok push_ok sidx_ok)
open Specret (Instructions Values read_row)

abbrev Types := alloc.vec.Vec ssa.ValType
abbrev ValFacts := alloc.vec.Vec witness.ValFact

/-- The wrapper's integer conversion sends failed unboxes to slow block 1.
Its other arguments keep their original slots at this stage. -/
inductive IntArgument (requested : ssa.ValType) (original : Option ssa.ValType) (boxed : ssa.ValId) :
    List ssa.SsaInstr → ssa.ValId → Prop where
  | unchanged : requested ≠ .I64 ∨ original ≠ some .Term → IntArgument requested original boxed [] boxed
  | specialized (raw : ssa.ValId) : requested = .I64 → original = some .Term →
      IntArgument requested original boxed [.UnboxI64 raw boxed 1#u32] raw

private theorem int_argument_step {sp : Slice ssa.ValType} {original : Types} {facts initialFacts finalFacts : ValFacts}
    {params wp args args' : Values} {types types' : Types} {code code' : Instructions} {i j : Usize}
    (run : opt.dualabi.specialize_loop5.body sp original facts params wp i types initialFacts code args =
      ok (.cont (j, types', finalFacts, code', args'))) :
    i + 1#usize = ok j ∧ ∃ requested boxed emitted slot,
      sp.val[i.val]? = some requested ∧ wp.val[i.val]? = some boxed ∧
      IntArgument requested original.val[i.val]? boxed emitted slot ∧
      code'.val = code.val ++ emitted ∧ args'.val = args.val ++ [slot] := by
  simp only [opt.dualabi.specialize_loop5.body, lift, bind_ok] at run
  split at run
  · obtain ⟨requested, ty, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨within, value⟩ := sidx_ok _ _ _ ty
    have chosen := (List.getElem?_eq_getElem within).trans (congrArg some value.symm)
    have unconverted {code' : Instructions} {args' : Values} {types' : Types} {finalFacts : ValFacts}
        (unchanged : requested ≠ .I64 ∨ original.val[i.val]? ≠ some .Term)
        (step : (do
          let arg ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ssa.ValId) wp i
          let next ← alloc.vec.Vec.push args arg
          ok (types, initialFacts, code, next)) = ok (types', finalFacts, code', args')) :
        ∃ boxed emitted slot, wp.val[i.val]? = some boxed ∧
          IntArgument requested original.val[i.val]? boxed emitted slot ∧
          code'.val = code.val ++ emitted ∧ args'.val = args.val ++ [slot] := by
      obtain ⟨boxed, read, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, push, step⟩ := (bind_eq_ok _ _ _).mp step
      cases Result.ok_injective step
      exact ⟨boxed, [], boxed, read_row read, .unchanged unchanged, List.append_nil _ |>.symm, push_ok _ _ _ push⟩
    cases requested <;> simp only [bind_ok, Bool.false_eq_true, ↓reduceIte] at run
    all_goals obtain ⟨⟨_, _, _, _⟩, edit, run⟩ := (bind_eq_ok _ _ _).mp run
    all_goals obtain ⟨_, inc, result⟩ := (bind_eq_ok _ _ _).mp run
    all_goals cases Result.ok_injective result
    case isTrue.I64.refl =>
      obtain ⟨old, oldRead, edit⟩ := (bind_eq_ok _ _ _).mp edit
      have oldAt := read_row oldRead
      cases old <;> simp only [bind_ok, Bool.false_eq_true, ↓reduceIte] at edit
      case Term =>
        obtain ⟨_, _, edit⟩ := (bind_eq_ok _ _ _).mp edit
        obtain ⟨_, _, edit⟩ := (bind_eq_ok _ _ _).mp edit
        obtain ⟨_, _, edit⟩ := (bind_eq_ok _ _ _).mp edit
        obtain ⟨_, _, edit⟩ := (bind_eq_ok _ _ _).mp edit
        split at edit
        · obtain ⟨_, _, edit⟩ := (bind_eq_ok _ _ _).mp edit
          obtain ⟨boxed, read, edit⟩ := (bind_eq_ok _ _ _).mp edit
          obtain ⟨_, emitted, edit⟩ := (bind_eq_ok _ _ _).mp edit
          obtain ⟨_, appended, edit⟩ := (bind_eq_ok _ _ _).mp edit
          cases Result.ok_injective edit
          exact ⟨inc, _, boxed, _, _, chosen, read_row read, .specialized _ rfl oldAt,
            push_ok _ _ _ emitted, push_ok _ _ _ appended⟩
        · obtain ⟨_, _, edit⟩ := (bind_eq_ok _ _ _).mp edit
          obtain ⟨_, _, edit⟩ := (bind_eq_ok _ _ _).mp edit
          obtain ⟨boxed, read, edit⟩ := (bind_eq_ok _ _ _).mp edit
          obtain ⟨_, emitted, edit⟩ := (bind_eq_ok _ _ _).mp edit
          obtain ⟨_, appended, edit⟩ := (bind_eq_ok _ _ _).mp edit
          cases Result.ok_injective edit
          exact ⟨inc, _, boxed, _, _, chosen, read_row read, .specialized _ rfl oldAt,
            push_ok _ _ _ emitted, push_ok _ _ _ appended⟩
      all_goals
        obtain ⟨boxed, emitted, slot, read, shape, moved, written⟩ :=
          unconverted (.inr (by rw [oldAt]; intro impossible; cases impossible)) edit
        exact ⟨inc, _, boxed, emitted, slot, chosen, read, shape, moved, written⟩
    all_goals
      obtain ⟨boxed, emitted, slot, read, shape, moved, written⟩ :=
        unconverted (.inl (by intro impossible; cases impossible)) edit
      exact ⟨inc, _, boxed, emitted, slot, chosen, read, shape, moved, written⟩
  · cases Result.ok_injective run

/-- The integer part of production wrapper construction reads every
parameter in order and appends its conversion and worker argument. -/
inductive IntArguments (sp : Slice ssa.ValType) (original : Types) (wp : Values) :
    Nat → List ssa.SsaInstr → List ssa.ValId → Prop where
  | initial : IntArguments sp original wp 0 [] []
  | append {i requested boxed emitted slot code args} : IntArguments sp original wp i code args →
      sp.val[i]? = some requested → wp.val[i]? = some boxed →
      IntArgument requested original.val[i]? boxed emitted slot →
      IntArguments sp original wp (i + 1) (code ++ emitted) (args ++ [slot])

theorem wrapper_integer_arguments {sp : Slice ssa.ValType} {original types types' : Types}
    {facts known known' : ValFacts} {params wp args : Values} {code : Instructions}
    (run : opt.dualabi.specialize_loop5 sp original facts params 0#usize types known wp
      (alloc.vec.Vec.new ssa.SsaInstr) (alloc.vec.Vec.with_capacity ssa.ValId params.len) =
      ok (types', known', code, args)) : IntArguments sp original wp params.val.length code.val args.val := by
  unfold opt.dualabi.specialize_loop5 at run
  refine loop_partial _
    (fun (index, _, _, instrs, toWorker) => index.val ≤ params.val.length ∧
      IntArguments sp original wp index.val instrs.val toWorker.val)
    (fun (_, _, instrs, toWorker) => IntArguments sp original wp params.val.length instrs.val toWorker.val)
    ?_ _ ⟨Nat.zero_le _, .initial⟩ _ run
  rintro ⟨index, types, known, instrs, toWorker⟩ ⟨within, prior⟩
  constructor
  · intro out stop
    simp only [opt.dualabi.specialize_loop5.body] at stop
    split at stop
    · simp [bind_eq_ok] at stop
    · rename_i endOfParameters
      cases Result.ok_injective stop
      have indexEq : index.val = params.val.length := le_antisymm within (by simpa using endOfParameters)
      exact indexEq ▸ prior
  · rintro ⟨next, types', known', instrs', toWorker'⟩ step
    obtain ⟨inc, req, boxed, emitted, slot, selected, read, shape, appended, written⟩ := int_argument_step step
    have changed := add1_ok _ _ inc
    have inside : index.val < params.val.length := by
      by_contra! beyond
      have stop : ¬ index < params.len := by simpa using beyond
      simp [opt.dualabi.specialize_loop5.body, stop] at step
    refine ⟨by omega, ?_⟩
    rw [changed, appended, written]
    exact .append prior selected read shape

end BeamcProofs.Opt.Extracted.DualAbi
