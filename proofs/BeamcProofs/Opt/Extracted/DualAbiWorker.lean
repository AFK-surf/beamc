import BeamcProofs.Opt.Extracted.DualAbiWrapper

namespace BeamcProofs.Opt.Extracted.DualAbi

open Aeneas Aeneas.Std Result ControlFlow BeamcCore.Opt
open BeamcProofs.Ssa (add1_ok bind_eq_ok push_ok sidx_ok)
open Specret (Functions Instructions Values read_row)

set_option maxHeartbeats 1200000 in
private theorem rebox_argument_step {sp : Slice ssa.ValType} {original : Types} {params : Values}
    {fi wid i j : Usize} {fs fs' : Functions} {known known' : opt.facts.Facts}
    {raw raw' args args' : Values} {code code' : Instructions}
    (run : opt.dualabi.specialize_loop2.body fi sp original params wid fs known i raw code args =
      ok (.cont (fs', known', j, raw', code', args'))) :
    i + 1#usize = ok j ∧ ∃ requested value boxed emitted,
      sp.val[i.val]? = some requested ∧ BoxConversion requested original.val[i.val]? value emitted boxed ∧
      raw'.val = raw.val ++ [value] ∧ code'.val = code.val ++ emitted ∧ args'.val = args.val ++ [boxed] := by
  simp only [opt.dualabi.specialize_loop2.body] at run
  split at run
  · obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨requested, ty, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨inside, selected⟩ := sidx_ok _ _ _ ty
    have chosen := (List.getElem?_eq_getElem inside).trans (congrArg some selected.symm)
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨fact, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨⟨_, put⟩, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨⟨value, next, updated⟩, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, allocated, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨⟨_, _⟩, pair, run⟩ := (bind_eq_ok _ _ _).mp run
    have copied {nextArgs : Values} {nextCode : Instructions} {nextFunctions : Functions}
        {nextFacts : opt.facts.Facts}
        (unchanged : requested ≠ .I64 ∧ requested ≠ .F64 ∨ original.val[i.val]? ≠ some .Term)
        (run : (do
          let out ← alloc.vec.Vec.push args value
          ok (put next, updated, code, out)) = ok (nextFunctions, nextFacts, nextCode, nextArgs)) :
        ∃ boxed emitted, BoxConversion requested original.val[i.val]? value emitted boxed ∧
          nextCode.val = code.val ++ emitted ∧ nextArgs.val = args.val ++ [boxed] := by
      obtain ⟨_, push, run⟩ := (bind_eq_ok _ _ _).mp run
      cases Result.ok_injective run
      exact ⟨value, [], .unchanged unchanged, List.append_nil _ |>.symm, push_ok _ _ _ push⟩
    cases requested <;> cases Result.ok_injective pair
    all_goals simp only [bind_ok, Bool.false_eq_true, ↓reduceIte] at run
    all_goals obtain ⟨⟨_, _, _, _⟩, edit, run⟩ := (bind_eq_ok _ _ _).mp run
    all_goals obtain ⟨_, inc, run⟩ := (bind_eq_ok _ _ _).mp run
    all_goals cases Result.ok_injective run
    all_goals refine ⟨inc, ?_⟩
    all_goals try
      fail_if_success guard_hyp chosen :~ sp.val[i.val]? = some ssa.ValType.I64
      fail_if_success guard_hyp chosen :~ sp.val[i.val]? = some ssa.ValType.F64
      obtain ⟨boxed, emitted, shape, moved, passed⟩ :=
        copied (.inl ⟨(by intro impossible; cases impossible), (by intro impossible; cases impossible)⟩) edit
      exact ⟨_, value, boxed, emitted, chosen, shape, push_ok _ _ _ allocated, moved, passed⟩
    all_goals obtain ⟨old, read, edit⟩ := (bind_eq_ok _ _ _).mp edit
    all_goals have oldAt := read_row read
    all_goals cases old <;> simp only [bind_ok, Bool.false_eq_true, ↓reduceIte] at edit
    all_goals try
      fail_if_success guard_hyp oldAt :~ original.val[i.val]? = some ssa.ValType.Term
      obtain ⟨boxed, emitted, shape, moved, passed⟩ :=
        copied (.inr (by rw [oldAt]; intro impossible; cases impossible)) edit
      exact ⟨_, value, boxed, emitted, chosen, shape, push_ok _ _ _ allocated, moved, passed⟩
    · obtain ⟨⟨_, _⟩, _, edit⟩ := (bind_eq_ok _ _ _).mp edit
      obtain ⟨_, _, edit⟩ := (bind_eq_ok _ _ _).mp edit
      obtain ⟨⟨boxed, _, _⟩, _, edit⟩ := (bind_eq_ok _ _ _).mp edit
      obtain ⟨_, emitted, edit⟩ := (bind_eq_ok _ _ _).mp edit
      obtain ⟨_, passed, edit⟩ := (bind_eq_ok _ _ _).mp edit
      cases Result.ok_injective edit
      exact ⟨_, value, boxed, _, chosen, .integer boxed rfl oldAt, push_ok _ _ _ allocated,
        push_ok _ _ _ emitted, push_ok _ _ _ passed⟩
    · obtain ⟨⟨_, _⟩, _, edit⟩ := (bind_eq_ok _ _ _).mp edit
      obtain ⟨⟨boxed, _, _⟩, _, edit⟩ := (bind_eq_ok _ _ _).mp edit
      obtain ⟨dsts, dstsRead, edit⟩ := (bind_eq_ok _ _ _).mp edit
      obtain ⟨sources, sourcesRead, edit⟩ := (bind_eq_ok _ _ _).mp edit
      obtain ⟨_, emitted, edit⟩ := (bind_eq_ok _ _ _).mp edit
      obtain ⟨_, passed, edit⟩ := (bind_eq_ok _ _ _).mp edit
      cases Result.ok_injective edit
      exact ⟨_, value, boxed, [.Prim dsts .FloatBox sources none], chosen,
        .float rfl oldAt ⟨rfl, singleton_values dstsRead, singleton_values sourcesRead, rfl⟩,
        push_ok _ _ _ allocated, push_ok _ _ _ emitted, push_ok _ _ _ passed⟩
  · cases Result.ok_injective run

/-- The production worker takes raw parameters in the requested order and
passes their boxed equivalents to its relocated original entry. -/
inductive WorkerArguments (sp : Slice ssa.ValType) (original : Types) :
    Nat → List ssa.ValId → List ssa.SsaInstr → List ssa.ValId → Prop where
  | initial : WorkerArguments sp original 0 [] [] []
  | append {i requested value boxed emitted raw instrs args} : WorkerArguments sp original i raw instrs args →
      sp.val[i]? = some requested → BoxConversion requested original.val[i]? value emitted boxed →
      WorkerArguments sp original (i + 1) (raw ++ [value]) (instrs ++ emitted) (args ++ [boxed])

theorem worker_box_arguments {sp : Slice ssa.ValType} {original : Types} {params : Values}
    {fi wid : Usize} {fs fs' : Functions} {known known' : opt.facts.Facts}
    {raw args : Values} {code : Instructions}
    (run : opt.dualabi.specialize_loop2 fs known fi sp original params 0#usize wid
      (alloc.vec.Vec.with_capacity ssa.ValId sp.len) (alloc.vec.Vec.new ssa.SsaInstr)
      (alloc.vec.Vec.with_capacity ssa.ValId sp.len) = ok (fs', known', raw, code, args)) :
    WorkerArguments sp original sp.val.length raw.val code.val args.val := by
  unfold opt.dualabi.specialize_loop2 at run
  refine loop_partial _
    (fun (_, _, i, raw, code, args) => i.val ≤ sp.val.length ∧ WorkerArguments sp original i.val raw.val code.val args.val)
    (fun (_, _, raw, code, args) => WorkerArguments sp original sp.val.length raw.val code.val args.val)
    ?_ _ ⟨Nat.zero_le _, .initial⟩ _ run
  rintro ⟨_, _, i, raw, code, args⟩ ⟨within, prior⟩
  constructor
  · intro out stop
    simp only [opt.dualabi.specialize_loop2.body] at stop
    split at stop
    · simp [bind_eq_ok] at stop
    · rename_i endOfParameters
      cases Result.ok_injective stop
      have endIndex : i.val = sp.val.length := le_antisymm within (by simpa using endOfParameters)
      exact endIndex ▸ prior
  · rintro ⟨_, _, j, raw', code', args'⟩ step
    obtain ⟨inc, _, _, _, _, selected, shape, received, appended, forwarded⟩ := rebox_argument_step step
    have changed := add1_ok _ _ inc
    have inside : i.val < sp.val.length := by
      by_contra! beyond
      have stop : ¬ i < sp.len := by simpa using beyond
      simp [opt.dualabi.specialize_loop2.body, stop] at step
    refine ⟨by omega, ?_⟩
    rw [changed, received, appended, forwarded]
    exact .append prior selected shape

end BeamcProofs.Opt.Extracted.DualAbi
