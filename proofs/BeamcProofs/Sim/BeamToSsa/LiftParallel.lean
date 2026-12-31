import BeamcProofs.Sim.BeamToSsa.LiftProgram

namespace BeamcProofs.Sim.BeamToSsa.LiftParallel

open Aeneas Aeneas.Std Result ControlFlow BeamcCore.Opt
open BeamcCore.Lift.ssa.program (LiftPlan append_lifted_function append_nodes append_nodes_loop
  lift_prepare lift_planned lift_finish lift_program lift_program_functions lift_program_functions_loop
  program_tables)
open BeamcCore.Lift.ssa.lift (lift_function)
open BeamcProofs.Ssa (bind_eq_ok spec_iff_ok)
open BeamcProofs.Opt.Extracted

abbrev Literals := alloc.vec.Vec ssa.LitNode
abbrev Functions := alloc.vec.Vec ssa.SsaFunction

private theorem clone_literal (node : ssa.LitNode) :
    ssa.LitNode.Insts.CoreCloneClone.clone node = ok node := by
  have bytes := BeamcProofs.Opt.FullPassSound.Fold.clone_vector
    core.clone.CloneU8 (fun _ => rfl)
  have indices := BeamcProofs.Opt.FullPassSound.Fold.clone_vector
    core.clone.CloneU32 (fun _ => rfl)
  cases node <;>
    simp only [ssa.LitNode.Insts.CoreCloneClone.clone, bytes, indices, lift, bind_ok]

private theorem append_nodes_success (pool nodes : Literals)
    (capacity : pool.val.length + nodes.val.length ≤ Usize.max) :
    ∃ out, append_nodes pool (alloc.vec.Vec.deref nodes) = ok out ∧
      out.val = pool.val ++ nodes.val := by
  let view := alloc.vec.Vec.deref nodes
  let body := fun (s : Literals × Usize) => append_nodes_loop.body view s.1 s.2
  have run (i : Usize) (current : Literals) (within : i.val ≤ nodes.val.length)
      (prefixEq : current.val = pool.val ++ nodes.val.take i.val) :
      ∃ out, loop body (current, i) = ok out ∧ out.val = pool.val ++ nodes.val := by
    induction measure : nodes.val.length - i.val using Nat.strong_induction_on
      generalizing current i with
    | ind size ih =>
      by_cases inside : i.val < nodes.val.length
      · let node := nodes.val[i.val]
        have inserted : Slice.index_usize view i = ok node := by
          simp [view, Slice.index_usize, List.getElem?_eq_getElem inside, node]
        have space : current.val.length < Usize.max := by
          simp [prefixEq, Nat.min_eq_left within]
          omega
        obtain ⟨next, pushed, nextValues⟩ :=
          (spec_iff_ok _ _).mp (alloc.vec.Vec.push_spec current node space)
        have limit : i.val < Usize.max := by omega
        obtain ⟨successor, advanced, nextIndex⟩ :
            ∃ j : Usize, i + 1#usize = ok j ∧ j.val = i.val + 1 := by
          have okAdd := UScalar.add_spec (x := i) (y := 1#usize) (by scalar_tac)
          simpa using (spec_iff_ok _ _).mp okAdd
        have nextPrefix : next.val = pool.val ++ nodes.val.take successor.val := by
          rw [nextValues, prefixEq, nextIndex, List.take_succ_eq_append_getElem inside, List.append_assoc]
        obtain ⟨out, nextRun, outPool⟩ := ih (nodes.val.length - successor.val)
          (by omega) successor next (by omega) nextPrefix rfl
        refine ⟨out, ?_, outPool⟩
        have insideView : i.val < view.val.length := by simpa [view] using inside
        have step : body (current, i) = ok (cont (next, successor)) := by
          simp [body, append_nodes_loop.body, insideView, inserted, clone_literal, pushed, advanced]
        rw [loop.eq_1, step, bind_ok]
        exact nextRun
      · have endAt : i.val = nodes.val.length := by omega
        refine ⟨current, ?_, by simpa [endAt] using prefixEq⟩
        have noMore : ¬ i.val < view.val.length := by simpa [view] using inside
        have step : body (current, i) = ok (done current) := by
          simp [body, append_nodes_loop.body, noMore]
        rw [loop.eq_1, step, bind_ok]
  exact run 0#usize pool (by simp) (by simp)

private theorem program_tables_of_finish {plan : LiftPlan} {planned : Functions}
    {locals : alloc.vec.Vec Literals} {p : ssa.SsaProgram}
    (finished : lift_finish plan planned locals = ok (.Ok p)) :
    program_tables plan.prog plan.ctx p.functions p.literals plan.exports_in_order.deref
      plan.fun_keys.deref plan.records 0#u64 = ok (.Ok p) := by
  obtain ⟨stitch, _, _, _, _, _⟩ := LiftProgram.lift_finish_tables finished
  rw [lift_finish, stitch, bind_ok] at finished
  exact finished

/-- An independently checked relocated row supplies the actual shifted
lifter and verifier results. This is a success condition, whereas the
paired dispatcher theorem relates two already-successful executions. -/
def VerifiedAtPrefixes (plan : LiftPlan) (planned : Functions) (locals : alloc.vec.Vec Literals)
    (parallel : ssa.SsaProgram) : Prop :=
  ∀ (i : Usize) (pool : Literals) f localLits,
    planned.val[i.val]? = some f → locals.val[i.val]? = some localLits →
    pool.val = LiftAssembly.poolPrefix plan.literals locals.deref i.val →
    ∃ moved, parallel.functions.val[i.val]? = some moved ∧
      lift_function plan.prog plan.ctx pool.deref (UScalar.cast .U32 i) =
        ok (.Ok (moved, localLits)) ∧
      BeamcCore.Lift.ssa.verify.verify_function moved = ok (.Ok ())

/-- Build the actual sequential run from finished parallel assembly and
per-function checked runs at the stitched literal prefixes. -/
theorem sequential_of_verified_prefixes {prog : BeamcCore.Lift.beam.BeamProgram}
    {plan : LiftPlan} {planned : Functions} {locals : alloc.vec.Vec Literals} {p : ssa.SsaProgram}
    (prepared : lift_prepare prog = ok (.Ok plan))
    (finished : lift_finish plan planned locals = ok (.Ok p))
    (rows : VerifiedAtPrefixes plan planned locals p) :
    lift_program prog = ok (.Ok p) := by
  obtain ⟨stitch, _, _, _, _, _⟩ := LiftProgram.lift_finish_tables finished
  obtain ⟨width, poolFinal, _⟩ := LiftAssembly.stitch_lifted_functions_spec stitch
  let n := alloc.vec.Vec.len plan.ctx.funcs
  have counts : planned.val.length = n.val ∧ locals.val.length = planned.val.length := by
    by_contra bad
    have rejected := LiftAssembly.stitch_wrong_count n planned plan.literals locals.deref (by
      simpa only [BeamcProofs.Ssa.deref_val, not_and_or] using bad)
    rw [rejected] at stitch
    cases Result.ok_injective stitch
  let prefixAt := LiftAssembly.poolPrefix plan.literals locals.deref
  let body := fun (s : Literals × Functions × Usize) =>
    lift_program_functions_loop.body plan.prog plan.ctx.atoms plan.ctx.extra
      plan.ctx.funcs plan.ctx.mods n s.1 s.2.1 s.2.2
  have run (i : Usize) (pool : Literals) (functions : Functions) (within : i.val ≤ n.val)
      (poolEq : pool.val = prefixAt i.val) (funcsEq : functions.val = p.functions.val.take i.val) :
      loop body (pool, functions, i) = ok (.Ok p.functions, p.literals) := by
    induction measure : n.val - i.val using Nat.strong_induction_on generalizing i pool functions with
    | ind size ih =>
      by_cases ending : i = n
      · subst i
        have finalFunctions : functions = p.functions := (alloc.vec.Vec.eq_iff _ _).mpr (by
          rw [funcsEq, ← counts.1, ← width, List.take_length])
        have finalPool : pool = p.literals := (alloc.vec.Vec.eq_iff _ _).mpr (by
          rw [poolEq, poolFinal]
          simp [prefixAt, counts.1, counts.2])
        subst functions pool
        rw [loop.eq_1]
        simp [body, lift_program_functions_loop.body]
      · have beforeEnd : i.val < n.val := by
          have ne : i.val ≠ n.val := fun h => ending (UScalar.eq_of_val_eq h)
          omega
        have plannedIn : i.val < planned.val.length := by omega
        have localsIn : i.val < locals.val.length := by omega
        have stitchedIn : i.val < p.functions.val.length := by omega
        let localLits := locals.val[i.val]
        obtain ⟨moved, movedAt, lifted, verified⟩ :=
          rows i pool planned.val[i.val] localLits
            (List.getElem?_eq_getElem plannedIn) (List.getElem?_eq_getElem localsIn) poolEq
        have prefixNext : prefixAt (i.val + 1) = pool.val ++ localLits.val := by
          rw [poolEq]
          simp only [prefixAt, LiftAssembly.poolPrefix, BeamcProofs.Ssa.deref_val]
          rw [List.take_succ_eq_append_getElem localsIn]
          simp only [List.flatMap_append, List.flatMap_singleton, List.append_assoc, localLits]
        have fits : pool.val.length + localLits.val.length ≤ Usize.max := by
          have suffix : (locals.val.take (i.val + 1)).flatMap (·.val) ++
              (locals.val.drop (i.val + 1)).flatMap (·.val) = locals.val.flatMap (·.val) := by
            rw [← List.flatMap_append, List.take_append_drop]
          calc
            _ = (prefixAt (i.val + 1)).length := by rw [prefixNext, List.length_append]
            _ ≤ p.literals.val.length := by
              rw [poolFinal]
              simp only [prefixAt, LiftAssembly.poolPrefix, BeamcProofs.Ssa.deref_val,
                List.take_length, List.length_append]
              exact Nat.add_le_add_left (by rw [← suffix, List.length_append]; exact Nat.le_add_right _ _) _
            _ ≤ Usize.max := p.literals.property
        obtain ⟨nextPool, copied, nextPoolEq⟩ := append_nodes_success pool localLits fits
        have functionsRoom : functions.val.length < Usize.max := by
          have ub : n.val ≤ Usize.max := by simp [n]
          simp [funcsEq, Nat.min_eq_left (by omega : i.val ≤ p.functions.val.length)]
          omega
        obtain ⟨nextFunctions, pushed, nextFuncsEq⟩ :=
          (spec_iff_ok _ _).mp (alloc.vec.Vec.push_spec functions moved functionsRoom)
        obtain ⟨j, advance, nextIndex⟩ : ∃ j : Usize, i + 1#usize = ok j ∧ j.val = i.val + 1 := by
          have ub : n.val ≤ Usize.max := by simp [n]
          have okAdd := UScalar.add_spec (x := i) (y := 1#usize) (by scalar_tac)
          simpa using (spec_iff_ok _ _).mp okAdd
        have contents : nextFunctions.val = p.functions.val.take j.val := by
          have found : p.functions.val[i.val] = moved :=
            Option.some.inj ((List.getElem?_eq_getElem stitchedIn).symm.trans movedAt)
          rw [nextFuncsEq, funcsEq, nextIndex, List.take_succ_eq_append_getElem stitchedIn, found]
        have nextRun := ih (n.val - j.val) (by omega) j nextPool nextFunctions (by omega)
          (by rw [nextPoolEq, nextIndex, prefixNext]) contents rfl
        have appended : append_lifted_function plan.prog plan.ctx pool functions (UScalar.cast .U32 i) =
            ok (.Ok (), nextPool, nextFunctions) := by
          simp [append_lifted_function, lifted, verified, copied, pushed, core.result.Result.Insts.CoreOpsTry.branch]
        rw [loop.eq_1]
        have bodyRun : body (pool, functions, i) = ok (cont (nextPool, nextFunctions, j)) := by
          simp [body, lift_program_functions_loop.body, ending, lift, bind_ok, appended, advance]
        rw [bodyRun, bind_ok]
        exact nextRun
  have rounds : lift_program_functions plan.prog plan.ctx plan.literals =
      ok (.Ok p.functions, p.literals) := by
    unfold lift_program_functions lift_program_functions_loop
    exact run 0#usize plan.literals (alloc.vec.Vec.with_capacity ssa.SsaFunction n)
      (by simp) (by simp [prefixAt, LiftAssembly.poolPrefix]) (by simp [alloc.vec.Vec.with_capacity])
  simpa [lift_program, BeamcCore.Lift.ssa.program.lift_program_mode, prepared, rounds, core.result.Result.Insts.CoreOpsTry.branch] using
    program_tables_of_finish finished

/-- Parallel success implies production sequential success when the prefix
of every function is its planned base. The last function can still add
literals. No sequential result or relocated verifier witness is required. -/
theorem sequential_at_prepared_base {prog : BeamcCore.Lift.beam.BeamProgram}
    {plan : LiftPlan} {planned : Functions} {locals : alloc.vec.Vec Literals} {p : ssa.SsaProgram}
    (prepared : lift_prepare prog = ok (.Ok plan))
    (finished : lift_finish plan planned locals = ok (.Ok p))
    (sameBase : ∀ i < planned.val.length,
      LiftAssembly.poolPrefix plan.literals locals.deref i = plan.literals.val)
    (plannedLift : ∀ (i : Usize) f localLits,
      planned.val[i.val]? = some f → locals.val[i.val]? = some localLits →
        lift_planned plan i = ok (.Ok (f, localLits))) :
    lift_program prog = ok (.Ok p) := by
  apply sequential_of_verified_prefixes prepared finished
  intro i pool f localLits atFunction atLits prefixEq
  have prefixBase := sameBase i.val (List.getElem?_eq_some_iff.mp atFunction).1
  have samePool : pool = plan.literals := (alloc.vec.Vec.eq_iff _ _).mpr (prefixEq.trans prefixBase)
  subst pool
  obtain ⟨stitch, _, _, _, _, _⟩ := LiftProgram.lift_finish_tables finished
  obtain ⟨_, _, rows⟩ := LiftAssembly.stitch_lifted_functions_spec stitch
  obtain ⟨moved, movedAt, _, before, delta, stitchPrefix, offset, rebased⟩ := rows i.val f atFunction
  have beforeEq : before = plan.literals := (alloc.vec.Vec.eq_iff _ _).mpr (stitchPrefix.trans prefixBase)
  subst before
  have zero : delta = 0#u32 := by
    apply UScalar.eq_of_val_eq
    have arith := UScalar.sub_equiv (UScalar.cast .U32 plan.literals.len)
      (UScalar.cast .U32 plan.literals.len)
    rw [offset] at arith
    simpa using arith.2.1
  subst delta
  have same : f = moved := by simpa [ssa.program.rebase_literals] using rebased
  subst moved
  obtain ⟨lifted, verified⟩ := LiftProgram.planned_function_verified (plannedLift i f localLits atFunction atLits)
  exact ⟨f, movedAt, lifted, verified⟩

end BeamcProofs.Sim.BeamToSsa.LiftParallel
