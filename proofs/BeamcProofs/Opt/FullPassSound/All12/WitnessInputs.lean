import BeamcProofs.Frontend.DecodeTables
import BeamcProofs.Opt.FullPassSound.Pipeline
import BeamcCore.Opt.Types

namespace BeamcProofs.Opt.FullPassSound.WitnessInputs

open Aeneas Aeneas.Std BeamcCore.Opt
open Frontend Spec

/-! Concrete inputs for the single-export and arithmetic native witnesses. -/

def identityLinkage : Linkage :=
  { names := ["m", "f", "erlang", "load_nif"]
    builtin := fun _ _ _ => false }

def identityRuntime : Runtime Unit :=
  { atoms := { erlang := 2, loadNif := 3 }
    tryClauseAtom := 0
    exceptionExitAtom := 0
    infinityAtom := 0
    timeoutValueAtom := 0
    allAtom := 0
    sliceReds := 4000
    markerSlots := 8
    invokeBif := fun w _ => (.returned (.int 0), w)
    send := fun w _ _ _ => (.returned (.int 0), w)
    fetch := fun w _ => ([], w)
    wait := fun w _ _ => (.timedOut, w) }

def identityProcess : Process Unit :=
  { pid := ⟨0, 0, 0, 0⟩
    reds := 4000
    heap := {}
    mailbox := {}
    world := () }

def identityCall : ExportedCall :=
  { modAtom := 0, funAtom := 1, args := [.int 42] }

def positiveCosts : Nat → Option Nat := fun _ => some 1

def emptyFacts : opt.facts.Facts :=
  { vals := alloc.vec.Vec.new _
    rets := alloc.vec.Vec.new _
    exec := alloc.vec.Vec.new _
    accepted := { words := alloc.vec.Vec.new _ } }

def zeroEscapeStats : opt.escape.EscapeStats :=
  { stack_alloc := 0#u32, move_on_send := 0#u32, inplace_reuse_verified := 0#u32, rejected := 0#u32 }

def arithConstLinkage : Linkage where
  names := ["false", "true", "ok", "error", "undefined", "badarg", "badarith",
    "badmatch", "function_clause", "case_clause", "if_clause", "undef", "badarity",
    "badfun", "badmap", "badkey", "badrecord", "system_limit", "normal", "kill",
    "killed", "exit", "throw", "nil", "dynamic_code_loading_disabled",
    "arith", "sum", "erlang", "+", "load_nif"]
  builtin := fun _ _ _ => false

def arithConstRuntime : Runtime Unit where
  atoms := ⟨27, 29⟩
  tryClauseAtom := 0
  exceptionExitAtom := 0
  infinityAtom := 0
  timeoutValueAtom := 0
  allAtom := 0
  invokeBif := fun world _ => (.raised ⟨.error, .atom atomUndef, .nil⟩, world)
  send := fun world _ _ msg => (.returned msg, world)
  fetch := fun world _ => ([], world)
  wait := fun world _ _ => (.blocked, world)

def arithProcess : Process Unit := ⟨⟨0, 0, 1, 0⟩, 10, #[], {}, ()⟩

def arithCall : ExportedCall := ⟨25, 26, [.int 20, .int 22]⟩

end BeamcProofs.Opt.FullPassSound.WitnessInputs
