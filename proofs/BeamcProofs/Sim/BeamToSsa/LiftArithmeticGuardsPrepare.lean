import BeamcProofs.Sim.BeamToSsa.LiftArithmeticGuardsAtoms
import BeamcProofs.Sim.BeamToSsa.LiftFixtureAtomSeed

namespace BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.ArithmeticGuards

open Aeneas Aeneas.Std Result BeamcCore.Lift BeamcCore.Opt
open BeamcCore.Lift.ssa.program LiftFixtureAtoms
open scoped Evaluation

set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
set_option cbv.maxSteps 1200000

private def seedCollector : ssa.atoms.AtomCollector := ⟨vec (appearances.val.take 32) (by
  change 32 ≤ Usize.max
  scalar_tac)⟩

private def extraAppearances : Array U32 7#usize :=
  Array.make 7#usize [25#u32, 26#u32, 27#u32, 28#u32, 29#u32, 30#u32, 31#u32]

section
local macro "bif_row" : tactic =>
  `(tactic| (simp only [Array.index_usize, Array.getElem?_Usize_eq, ssa.bifs.BIF_ROWS,
    Array.make_val]; with_unfolding_all rfl))

private theorem bifRow34 :
    ssa.bifs.BIF_ROWS.index_usize 34#usize = ok ⟨toStr "code", toStr "reset_coverage", 1#u8⟩ := by
  bif_row

private theorem bifRow52 :
    ssa.bifs.BIF_ROWS.index_usize 52#usize = ok ⟨toStr "erl_debugger", toStr "toggle_instrumentations", 1#u8⟩ := by
  bif_row

private theorem bifRow57 :
    ssa.bifs.BIF_ROWS.index_usize 57#usize = ok ⟨toStr "erlang", toStr "*", 2#u8⟩ := by
  bif_row

private theorem bifRow59 :
    ssa.bifs.BIF_ROWS.index_usize 59#usize = ok ⟨toStr "erlang", toStr "+", 2#u8⟩ := by
  bif_row

private theorem bifRow61 :
    ssa.bifs.BIF_ROWS.index_usize 61#usize = ok ⟨toStr "erlang", toStr "-", 1#u8⟩ := by
  bif_row

private theorem bifRow62 :
    ssa.bifs.BIF_ROWS.index_usize 62#usize = ok ⟨toStr "erlang", toStr "-", 2#u8⟩ := by
  bif_row

private theorem bifRow63 :
    ssa.bifs.BIF_ROWS.index_usize 63#usize = ok ⟨toStr "erlang", toStr "--", 2#u8⟩ := by
  bif_row

private theorem bifRow65 :
    ssa.bifs.BIF_ROWS.index_usize 65#usize = ok ⟨toStr "erlang", toStr "/=", 2#u8⟩ := by
  bif_row

private theorem bifRow69 :
    ssa.bifs.BIF_ROWS.index_usize 69#usize = ok ⟨toStr "erlang", toStr "=<", 2#u8⟩ := by
  bif_row

private theorem bifRow139 :
    ssa.bifs.BIF_ROWS.index_usize 139#usize = ok ⟨toStr "erlang", toStr "error", 2#u8⟩ := by
  bif_row

private theorem bifRow279 :
    ssa.bifs.BIF_ROWS.index_usize 279#usize = ok ⟨toStr "erlang", toStr "seq_trace_print", 2#u8⟩ := by
  bif_row

attribute [local cbv_opaque] Array.index_usize ssa.bifs.BIF_ROWS

open Lean Meta in
local cbv_simproc ↓ useBifRow (Array.index_usize ssa.bifs.BIF_ROWS _) := fun call => do
  for rowTheorem in #[``bifRow34, ``bifRow52, ``bifRow57, ``bifRow59, ``bifRow61, ``bifRow62, ``bifRow63, ``bifRow65, ``bifRow69, ``bifRow139, ``bifRow279] do
    let proof := mkConst rowTheorem
    let some (_, input, output) := (← inferType proof).eq? | continue
    if ← withTransparency .all (isDefEq call input) then
      return .step output proof
  return .rfl

private theorem add_is_otp_bif :
    ssa.bifs.is_otp_bif_loop (toStr "erlang") (toStr "+") 2#u32 0#usize ssa.bifs.BIF_COUNT = ok true := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals conv_lhs => cbv

private theorem sub_is_otp_bif :
    ssa.bifs.is_otp_bif_loop (toStr "erlang") (toStr "-") 2#u32 0#usize ssa.bifs.BIF_COUNT = ok true := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals conv_lhs => cbv

private theorem mul_is_otp_bif :
    ssa.bifs.is_otp_bif_loop (toStr "erlang") (toStr "*") 2#u32 0#usize ssa.bifs.BIF_COUNT = ok true := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals conv_lhs => cbv

end

private theorem add_resolves :
    ssa.bifs.resolves_to_bif (toStr "erlang") (toStr "+") 2#u32 = ok true := by
  unfold ssa.bifs.resolves_to_bif
  rw [ssa.bifs.is_otp_bif, add_is_otp_bif, bind_ok]
  rfl

private theorem sub_resolves :
    ssa.bifs.resolves_to_bif (toStr "erlang") (toStr "-") 2#u32 = ok true := by
  unfold ssa.bifs.resolves_to_bif
  rw [ssa.bifs.is_otp_bif, sub_is_otp_bif, bind_ok]
  rfl

private theorem mul_resolves :
    ssa.bifs.resolves_to_bif (toStr "erlang") (toStr "*") 2#u32 = ok true := by
  unfold ssa.bifs.resolves_to_bif
  rw [ssa.bifs.is_otp_bif, mul_is_otp_bif, bind_ok]
  rfl

attribute [local cbv_opaque] ssa.bifs.is_otp_bif_loop ssa.bifs.resolves_to_bif
private theorem seeded : seed_atom_names ⟨alloc.vec.Vec.new String⟩ = ok (extraAppearances, seedCollector) := by
  rcases System.Platform.numBits_eq with bits | bits
  · have equation := (LiftFixtureAtoms.seeded32 bits).2
    simp only [ssa.atoms.AtomCollector.new, bind_ok] at equation
    exact equation
  · have equation := (LiftFixtureAtoms.seeded64 bits).2
    simp only [ssa.atoms.AtomCollector.new, bind_ok] at equation
    exact equation

private theorem collected : collect_input_modules beamProgram seedCollector =
    ok (.Ok (vec [32#u32], vec [vec []]), ⟨appearances⟩) := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals conv_lhs => cbv
  all_goals with_unfolding_all rfl

private theorem extra_ready : lift_prepare_with_on_load_loop0 extraAppearances atomTable
    (Array.repeat 7#usize 0#u32) 0#usize = ok (atomTable, TryCall.extraAtoms) := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals conv_lhs => cbv
  all_goals with_unfolding_all rfl

private def unresolved : ssa.program.ModCtx := { moduleContext with imports := vec [] }

private theorem builtTables :
    build_module_tables beamProgram atomTable (vec [32#u32]).deref
      (vec [vec []]).deref ⟨vec [], vec [], vec [], vec []⟩ =
    ok (.Ok (vec [unresolved], vec [(31#u64, 0#u32)]),
      ⟨vec [], vec [info], (planFromAtoms atomTable).fun_keys, (planFromAtoms atomTable).exports_in_order⟩) := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals
    conv_lhs => cbv
    finish_lift_reduction

private theorem resolvedAdd (keys deferred : Slice (U64 × U32)) :
    resolve_import beamModule unresolved keys deferred 0#usize = ok (.Ok (.Bif 25#u32 34#u32)) := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals
    conv_lhs => cbv
    with_unfolding_all change Std.bind (ssa.bifs.resolves_to_bif (toStr "erlang") (toStr "+")
      2#u32) _ = _
    rw [add_resolves, bind_ok]
    rfl

private theorem resolvedSub (keys deferred : Slice (U64 × U32)) :
    resolve_import beamModule unresolved keys deferred 1#usize = ok (.Ok (.Bif 25#u32 35#u32)) := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals
    conv_lhs => cbv
    with_unfolding_all change Std.bind (ssa.bifs.resolves_to_bif (toStr "erlang") (toStr "-")
      2#u32) _ = _
    rw [sub_resolves, bind_ok]
    rfl

private theorem resolvedMul (keys deferred : Slice (U64 × U32)) :
    resolve_import beamModule unresolved keys deferred 2#usize = ok (.Ok (.Bif 25#u32 36#u32)) := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals
    conv_lhs => cbv
    with_unfolding_all change Std.bind (ssa.bifs.resolves_to_bif (toStr "erlang") (toStr "*")
      2#u32) _ = _
    rw [mul_resolves, bind_ok]
    rfl

attribute [local cbv_opaque] resolve_import

open Lean Meta in
local cbv_simproc ↓ useResolvedImport (resolve_import _ _ _ _ _) := fun call => do
  let_expr resolve_import _ _ keys deferred _ := call | return .rfl
  for lookup in #[``resolvedAdd, ``resolvedSub, ``resolvedMul] do
    let proof := mkApp2 (mkConst lookup) keys deferred
    let some (_, input, output) := (← inferType proof).eq? | continue
    if ← withTransparency .all (isDefEq call input) then
      return .step output proof
  return .rfl

private theorem resolvedLoop :
    resolve_module_tables_loop beamProgram (planFromAtoms atomTable).exports_in_order.deref
      (vec []).deref (vec [unresolved]).deref (vec []) (vec []) 0#usize =
    ok (.Ok (vec []), (vec [moduleContext]).deref, vec []) := by
  unfold resolve_module_tables_loop
  rcases System.Platform.numBits_eq with bits | bits
  all_goals
    conv_lhs => cbv
    finish_lift_reduction

attribute [local cbv_opaque] resolve_module_tables_loop

open Lean Meta in
local cbv_simproc ↓ useResolvedLoop (resolve_module_tables_loop _ _ _ _ _ _ _) := fun call => do
  let proof := mkConst ``resolvedLoop
  let some (_, input, output) := (← inferType proof).eq? | return .rfl
  unless ← withTransparency .all (isDefEq call input) do return .rfl
  return .step output proof

-- Keep the next preparation action at the head while reducing the tuple
-- patterns of the preceding successful bind.
open Lean Meta Elab Tactic in
local elab "expose_lift_bind" : tactic => withMainContext do
  let goal ← getMainGoal
  let some (_, left, right) := (← goal.getType).eq? | throwError "expected an equation"
  let left ← withTransparency .all <| withCanUnfoldPred (fun _ info =>
    pure (info.name != ``Aeneas.Std.bind && info.name != ``Data.Coinductive.ITree.bind &&
      info.name != ``Aeneas.Std.Result.ok)) <| whnf left
  let goal ← goal.replaceTargetDefEq (← mkEq left right)
  replaceMainGoal [goal]

theorem prepare : lift_prepare beamProgram = ok (.Ok (planFromAtoms atomTable)) := by
  simp only [lift_prepare, lift_prepare_with_on_load, ssa.atoms.AtomCollector.new, bind_ok, seeded]
  change Std.bind (collect_input_modules beamProgram seedCollector) _ = _
  rw [collected, bind_ok]
  expose_lift_bind
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  expose_lift_bind
  rw [atoms_ready, bind_ok]
  change Std.bind (lift_prepare_with_on_load_loop0 extraAppearances atomTable
    (Array.repeat 7#usize 0#u32) 0#usize) _ = _
  rw [extra_ready, bind_ok]
  with_unfolding_all
    change Std.bind (build_module_tables beamProgram atomTable
      (vec [32#u32]).deref (vec [vec []]).deref ⟨vec [], vec [], vec [], vec []⟩) _ = _
  rw [builtTables, bind_ok]
  expose_lift_bind
  rw [bind_ok]
  rcases System.Platform.numBits_eq with bits | bits
  all_goals conv_lhs => cbv
  all_goals with_unfolding_all rfl

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.ArithmeticGuards
