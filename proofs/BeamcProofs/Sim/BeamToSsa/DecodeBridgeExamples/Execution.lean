import BeamcProofs.Sim.BeamToSsa.DecodeBridge

namespace BeamcProofs.Sim.BeamToSsa.DecodeBridgeFixtures

open Aeneas Aeneas.Std Result
open BeamcProofs.Frontend BeamcProofs.Opt.FullPassSound Spec FullMachine

def linkage : Linkage where
  names := ["false", "true", "ok", "error", "undefined", "badarg", "badarith",
    "badmatch", "function_clause", "case_clause", "if_clause", "undef", "badarity",
    "badfun", "badmap", "badkey", "badrecord", "system_limit", "normal", "kill",
    "killed", "exit", "throw", "nil", "dynamic_code_loading_disabled",
    "arith", "sum", "erlang", "+", "recv", "take", "ready", "ignore",
    "infinity", "load_nif", "try_clause", "timeout_value", "all",
    "local_calls", "ordinary", "tail", "tail_with_frame", "hidden", "module_info",
    "get_module_info", "reraise", "dynamic", "raw", "impossible", "EXIT"]
  builtin := fun m f a => m == 27 && f == 22 && a == 1

private def runtime : Runtime Unit where
  atoms := ⟨27, 34⟩
  tryClauseAtom := 35
  exceptionExitAtom := 49
  infinityAtom := 33
  timeoutValueAtom := 36
  allAtom := 37
  invokeBif := fun world req =>
    match req.modAtom, req.funAtom, req.args with
    | 27, 22, [reason] => (.raised ⟨.throw, reason, .cons (.int 17) .nil⟩, world)
    | _, _, _ => (.raised ⟨.error, .atom atomUndef, .nil⟩, world)
  send := fun world _ _ msg => (.returned msg, world)
  fetch := fun world _ => ([], world)
  wait := fun world _ _ => (.blocked, world)

def pid : EntityId := ⟨0, 0, 1, 0⟩

def runAtExport (program : FullSsa.Program) (modAtom funAtom fuel : Nat)
    (process : Process Unit) (args : List FullVal) :
    Option (Trace × Option (Final ⊕ State Unit)) :=
  match program.exports modAtom funAtom args.length with
  | .function pc =>
    let initial := State.initial ⟨modAtom, pc⟩ process args
    some (TracedStep.run (FullSsa.step runtime program) fuel initial)
  | _ => none

def runExport (bytes : Slice U8) (modAtom funAtom fuel : Nat)
    (process : Process Unit) (args : List FullVal) :
    Result (Option (Trace × Option (Final ⊕ State Unit))) := do
  let decoded ← decodeToFullSsa linkage bytes
  match decoded with
  | .Ok (some program) => ok (runAtExport program modAtom funAtom fuel process args)
  | _ => ok none

def runOptimizedExports (bytes : Slice U8) (modAtom : Nat) (exports : List Nat)
    (arg : FullVal) : Result (List (Option (Trace × Option (Final ⊕ State Unit)))) := do
  let decoded ← decodeToOptFullSsa [foldPass, selfCopyPass, localTailCallPass, forwardBranchPass] linkage bytes
  match decoded with
  | .Ok (some program) =>
    let process : Process Unit := ⟨pid, 10, #[], {}, ()⟩
    ok (exports.map fun funAtom => runAtExport program modAtom funAtom 32 process [arg])
  | _ => ok []

theorem noLiterals (m : beamc_core.beam.BeamModule) (empty : m.literals.val = []) :
    moduleToFullBeam linkage m = ok (projectModule linkage m []) := by
  simp only [moduleToFullBeam, empty, literalValues, bind_ok]

end BeamcProofs.Sim.BeamToSsa.DecodeBridgeFixtures
