import BeamcProofs.Opt.Extracted.SroaCallLowering
import BeamcProofs.Opt.Extracted.SroaInstall
/-
  The redirected call of a call edit lowers.

  The replaced call is a direct call of the wrapper's row that lowered in the
  caller, so it has no exception edge and passes as many arguments as the
  wrapper takes. Redirected to a worker of the same module with the
  wrapper's parameters, register-passed, and `arity` results, it lowers in
  the edited caller (`CallEdit.new_call_lowering`).
-/

namespace BeamcProofs.Opt.Extracted.Sroa

open Aeneas Aeneas.Std Result ControlFlow BeamcCore.Opt
open BeamcProofs.Spec FullMachine FullSsa
open BeamcProofs.Ssa (bind_eq_ok push_ok)
open Specret (read_row open_row written_row Values Blocks Functions Instructions)
open BeamcProofs.Opt.Extracted.CoreToFullSsa
open BeamcProofs.Opt.Extracted.CoreToFullSsa.Internal

local elab "coreHelper%" helper:ident : term => do
  let moduleName := `BeamcProofs.Opt.Extracted.CoreToFullSsa
  Lean.mkConstWithLevelParams (Lean.mkPrivateNameCore moduleName (moduleName.append helper.getId))

open Lean Elab Tactic in
local elab "unfold_direct_call" : tactic => do
  let moduleName := `BeamcProofs.Opt.Extracted.CoreToFullSsa
  let decl := mkIdent (Lean.mkPrivateNameCore moduleName (moduleName.append `directCall))
  evalTactic (← `(tactic| unfold $decl:ident at *))

variable {before after : Functions} {gi fi wid : Usize} {arity : U32} {tuple : ssa.ValId}

/-- The replaced call lowered in the caller: it has no exception edge, and
its callee is the function at the wrapper's row, taking as many parameters
as the call passes. -/
theorem CallEdit.replaced_call (edit : CallEdit before after gi fi wid arity tuple) {p0 : ssa.SsaProgram}
    {external : Exports} {source : Program} (lowered : program (funIndex := none) { p0 with functions := before } external = some source) :
    edit.fail = none ∧ ∃ wrapperFn, before.val[fi.val]? = some wrapperFn ∧
      wrapperFn.param_types.val.length = edit.args.val.length := by
  have callerIn : edit.caller ∈ ({ p0 with functions := before } : ssa.SsaProgram).functions.val :=
    List.mem_of_getElem? edit.callerAt
  obtain ⟨base0, code, callerLowered⟩ := program_function_some lowered callerIn
  unfold function at callerLowered
  cases hf : edit.caller.blocks.val.head? with
  | none => simp [hf] at callerLowered
  | some entry =>
    simp only [hf, Option.bind_eq_bind, Option.bind_some] at callerLowered
    cases hblocks : edit.caller.blocks.val.mapM
        (fun b => CoreToFullSsa.block edit.caller base0 entry.params.val (fun _ => none) b
          (programLink (funIndex := none) { p0 with functions := before })) with
    | none => simp [hblocks] at callerLowered
    | some blocks =>
      obtain ⟨rowCode, rowLowered⟩ := mapM_mem_some hblocks (List.mem_of_getElem? edit.oldAt)
      unfold CoreToFullSsa.block at rowLowered
      cases hbody : edit.old.instrs.val.mapM (fun i => instr edit.caller base0 entry.params.val i
          (programLink (funIndex := none) { p0 with functions := before })) with
      | none => simp [hbody] at rowLowered
      | some body =>
        obtain ⟨callCode, callLowered⟩ := mapM_mem_some hbody (List.mem_of_getElem? edit.originalAt)
        obtain ⟨ids, calleeId, _, shape⟩ := edit.onlyResult
        obtain ⟨_, _, rowAt, instrAt, direct⟩ := edit.location
        rw [edit.oldAt] at rowAt
        cases Option.some.inj rowAt
        rw [edit.originalAt] at instrAt
        cases Option.some.inj instrAt
        obtain ⟨dsts, calleeId', args', failure, instrShape, toFi, _⟩ := direct_result_sound direct
        rw [shape] at instrShape
        cases instrShape
        rw [shape] at callLowered
        cases hfail : edit.fail with
        | some _ => rw [hfail] at callLowered; simp [instr] at callLowered
        | none =>
          refine ⟨rfl, ?_⟩
          rw [hfail] at callLowered
          simp only [instr] at callLowered
          cases hd : (coreHelper% directCall) edit.caller.mod_atom.val entry.params.val
              (programLink (funIndex := none) { p0 with functions := before }) calleeId edit.args.val
              (.keepMany (ids.val.map (slot entry.params.val))) with
          | none => rw [hd] at callLowered; cases callLowered
          | some t =>
            unfold_direct_call
            cases hc : (programLink (funIndex := none) { p0 with functions := before }).callee calleeId with
            | none => simp [hc] at hd
            | some x =>
              obtain ⟨wrapperFn, pc⟩ := x
              simp only [hc, Option.bind_eq_bind, Option.bind_some] at hd
              split at hd
              · cases hd
              · rename_i fits
                simp only [ne_eq, Decidable.not_not] at fits
                simp only [programLink] at hc
                unfold callee at hc
                cases row : before.val[calleeId.val]? with
                | none => simp [row] at hc
                | some g =>
                  simp only [row, Option.bind_eq_bind, Option.bind_some] at hc
                  split at hc
                  · cases hc
                  · cases hfe : findEntry (moduleLayout { p0 with functions := before } g.mod_atom.val) calleeId with
                    | none => simp [hfe] at hc
                    | some pc' =>
                      simp only [hfe, Option.bind_some, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hc
                      obtain ⟨rfl, _⟩ := hc
                      have calleeFi : calleeId.val = fi.val := by
                        rw [← toFi]
                        simp
                      rw [calleeFi] at row
                      exact ⟨g, row, fits⟩

/-- **The redirected call lowers** in the program after the edit, given a
worker of the caller's module at `wid` with the wrapper's parameters,
register-passed, and `arity` results. -/
theorem CallEdit.new_call_lowering (edit : CallEdit before after gi fi wid arity tuple) {p0 : ssa.SsaProgram}
    {external : Exports} {source : Program} (lowered : program (funIndex := none) { p0 with functions := before } external = some source)
    {worker : ssa.SsaFunction} (workerAt : after.val[(UScalar.cast .U32 wid : U32).val]? = some worker)
    (workerId : worker.id = UScalar.cast .U32 wid) (workerConv : worker.conv = .UnboxedWorker)
    (workerModule : worker.mod_atom = edit.caller.mod_atom)
    (workerParams : ∀ f, before.val[fi.val]? = some f → worker.param_types = f.param_types)
    (workerResults : worker.ret_types.val.length = arity.val)
    (registers : RegisterParams worker) (base : Nat) (entry : List ssa.ValId) :
    ∃ b, instr edit.updated base entry edit.newCall (programLink (funIndex := none) { p0 with functions := after }) = some b := by
  obtain ⟨noExit, wrapperFn, wrapperAt, arityEq⟩ := edit.replaced_call lowered
  obtain ⟨pc, resolved⟩ := programLink_callee_of_function (p := { p0 with functions := after }) workerAt workerId
  obtain ⟨reps, reps_⟩ := registers
  have call := instr_worker_call (f := edit.updated) (base := base) (entry := entry)
    (dsts := edit.results) (args := edit.args) resolved
    (by rw [workerModule, edit.updated_shape])
    workerConv
    (by rw [workerParams wrapperFn wrapperAt, arityEq])
    (by rw [workerResults, edit.allocations.count])
    reps_
  simp only [CallEdit.newCall, noExit]
  exact ⟨_, call⟩

end BeamcProofs.Opt.Extracted.Sroa
