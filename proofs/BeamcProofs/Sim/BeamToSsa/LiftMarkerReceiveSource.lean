import BeamcProofs.Sim.BeamToSsa.LiftMarkerReceivePrepare
import BeamcProofs.Sim.BeamToSsa.LiftMarkerReceiveResults
import BeamcProofs.Sim.BeamToSsa.LiftSourceNames
import BeamcProofs.Sim.BeamToSsa.LiftSourceShadow

namespace BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.MarkerReceive

open Spec FullMachine BeamcCore.Opt BeamcCore.Lift
open BeamcProofs.Opt.Extracted

set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
set_option cbv.maxSteps 600000

def linkage : Frontend.Linkage := ⟨echoAtoms, fun _ _ _ => false, fun _ => none, fun _ => 0⟩
def literals : Nat → List (Option FullVal) := fun _ => []

private theorem source_some (table : ssa.atoms.AtomTable) :
    (LiftSourceNames.projectModules linkage (planFromAtoms table) literals).isSome = true := by
  with_unfolding_all rfl

def decoded (table : ssa.atoms.AtomTable) : LiftGuard.SourceProgram × LiftSourceNames.ModuleNames :=
  (LiftSourceNames.projectModules linkage (planFromAtoms table) literals).get (source_some table)

theorem source_projected (table : ssa.atoms.AtomTable) :
    LiftSourceNames.projectModules linkage (planFromAtoms table) literals = some (decoded table) :=
  (Option.some_get (source_some table)).symm

theorem source_entry (table : ssa.atoms.AtomTable) : (decoded table).1.tables.exports 31 32 1 = .function 2 := by
  have sp : (LiftGuard.projectSource linkage beamModule (literals 0)).isSome = true := by with_unfolding_all rfl
  refine (LiftSourceShadow.exports_single (mod := 31) (f := 32) (a := 1) (m := beamModule) (mc := moduleContext)
    (source_projected table) (by with_unfolding_all rfl) (by with_unfolding_all rfl) (by with_unfolding_all rfl)
    (by with_unfolding_all rfl) (Option.some_get sp).symm (by with_unfolding_all decide)
    (by with_unfolding_all decide) (LiftSourceShadow.bifShadowed_false (link := linkage) (m := 31) (f := 32) (a := 1) (sm := "m") (sf := "f")
      (by with_unfolding_all rfl) (by with_unfolding_all rfl) (by decide +kernel) (by decide +kernel)
      (by decide) (by decide +kernel) (by decide +kernel))).trans ?_
  with_unfolding_all rfl

private def referenceRows : Array FullBeam.Instr :=
  let info := FullBeam.Instr.raise .error (.lit (.atom atomFunctionClause)) (.lit .nil)
  let ret := FullBeam.Instr.ret (.reg 0)
  #[.jump 1, info, .jump 3,
    .exec .recvMarkerReserve [] [1],
    .exec .recvMarkerBind [.reg 1, .reg 0] [],
    .exec .recvMarkerUse [.reg 0] [],
    .exec .recvMarkerClear [.reg 0] [],
    .jump 8, .exec .loopRec [] [0] (some 15),
    .exec .requireExact [.reg 0, .lit (.int 7)] [] (some 12),
    .exec .removeMessage [] [], ret,
    .jump 13, .exec .recvNext [] [], .jump 7, .jump 16,
    .waitTimeout 7 (.lit (.int 5)),
    .exec .move [.lit (.int 0)] [0], ret, .jump 20]

private def sourceCode : LiftGuard.SourceProgram → Array LiftGuard.SourceInstruction
  | .reference p => (p.code 31).map .reference
  | .extended _ code => code 31

private theorem projected_rows (table : ssa.atoms.AtomTable) :
    sourceCode (decoded table).1 = referenceRows.map .reference := by
  with_unfolding_all rfl

private theorem source_fetch (table : ssa.atoms.AtomTable) (pc : Nat) :
    (decoded table).1.fetch ⟨31, pc⟩ = (referenceRows.map .reference)[pc]? := by
  rw [← projected_rows table]
  generalize (decoded table).1 = p
  cases p <;> simp [LiftGuard.SourceProgram.fetch, sourceCode]

def sourceStep (table : ssa.atoms.AtomTable) : Step := LiftGuard.sourceStep runtime (decoded table).1

private def sourceTables (table : ssa.atoms.AtomTable) : FullBeam.Program := (decoded table).1.tables

@[local cbv_eval] private theorem step_at_module (table : ssa.atoms.AtomTable)
    (pc : Nat) (regs : RegFile) (handlers : List Handler) (caught : Option (Handler × Exception))
    (stack : List Continuation) (process : Process World) :
    sourceStep table ⟨⟨⟨31, pc⟩, regs, handlers, caught⟩, stack, process⟩ =
    match referenceRows[pc]? with
    | none => .stuck
    | some ins =>
      FullBeam.exec runtime (sourceTables table) ⟨⟨⟨31, pc⟩, regs, handlers, caught⟩, stack, process⟩ ins := by
  have fetch := source_fetch table pc
  simp only [Array.getElem?_map] at fetch
  cases row : referenceRows[pc]? with
  | some ins =>
    rw [row] at fetch
    exact LiftGuard.source_fetch_reference runtime (decoded table).1 _ fetch
  | none =>
    rw [row] at fetch
    change (decoded table).1.fetch ⟨31, pc⟩ = none at fetch
    unfold sourceStep
    generalize (decoded table).1 = program at fetch ⊢
    cases program with
    | reference tables =>
      have absent : (tables.code 31)[pc]? = none := Option.map_eq_none_iff.mp fetch
      simp only [LiftGuard.sourceStep, FullBeam.step, State.currentModule, absent]
    | extended tables code =>
      change (code 31)[pc]? = none at fetch
      simp only [LiftGuard.sourceStep, State.currentModule, fetch]

attribute [local cbv_opaque] sourceStep sourceTables

private def scanning (input : FullVal) (scenario : Scenario) (mailbox : Mailbox) : State World :=
  let start := initial 7 input scenario
  { start.withRegs (start.frame.regs.write 1 (.int 0)) with
    process := { start.process with mailbox, world := (1, scenario) } }

section
attribute [local cbv_opaque] Prim.eval runtime initialMailbox beforeMarker atMarker
  referenceOf Mailbox.bind Mailbox.useMarker Mailbox.clearMarker
attribute [local cbv_eval] eval_reserve eval_bind eval_use eval_clear reference_of_ref use_reserved clear_reserved

private theorem marked_prefix (table : ssa.atoms.AtomTable) (ref : EntityId) (scenario : Scenario) (fuel : Nat) :
    TracedStep.run (sourceStep table) (fuel + 5) (initial 2 (.ref ref) scenario) =
      TracedStep.run (sourceStep table) fuel (scanning (.ref ref) scenario atMarker) := by
  conv_lhs => cbv
  rw [clear_reserved]
  simp only [Prod.eta]
  cases fuel <;> rfl

private theorem unmarked_prefix (table : ssa.atoms.AtomTable) (input : FullVal) (notRef : referenceOf input = none)
    (scenario : Scenario) (fuel : Nat) :
    TracedStep.run (sourceStep table) (fuel + 5) (initial 2 input scenario) =
      TracedStep.run (sourceStep table) fuel (scanning input scenario beforeMarker) := by
  conv_lhs => cbv
  simp only [notRef]
  simp only [Prod.eta]
  cases fuel <;> rfl

end

section
attribute [local cbv_opaque] FullVal.exactEq
attribute [local cbv_eval] exact_match

theorem source_blocked (table : ssa.atoms.AtomTable) (ref : EntityId) :
    Suspends (sourceStep table) (initial 2 (.ref ref) .blocked) 8 16 := by
  unfold Suspends
  refine ⟨?state, ?run, ?point, ?mailbox, ?finish, ?wake⟩
  case run =>
    rw [show 8 = 3 + 5 from rfl, marked_prefix]
    conv_lhs => cbv
  case point => rfl
  case mailbox => rfl
  case finish => conv_lhs => cbv
  case wake =>
    intro first
    refine ⟨?awakened, ?resume, ?point, ?mailbox⟩
    case resume => conv_lhs => cbv
    case point => rfl
    case mailbox => rfl

theorem source_expiry (table : ssa.atoms.AtomTable) (ref : EntityId) :
    Returns (sourceStep table) (initial 2 (.ref ref) .timedOut) 10 [.evYield] (.int 0) afterExpiry := by
  unfold Returns
  refine ⟨?state, ?run, ?mailbox, ?finish⟩
  case run =>
    rw [show 10 = 5 + 5 from rfl, marked_prefix]
    conv_lhs => cbv
  case mailbox => rfl
  case finish => conv_lhs => cbv

theorem source_arrived_hit (table : ssa.atoms.AtomTable) (ref : EntityId) (first : FullVal)
    (hit : first.exactEq (.int 7) = true) :
    Returns (sourceStep table) (initial 2 (.ref ref) (.arrived first)) 13
      [.evYield, .evRecv receiver first] first (afterRemoval first) := by
  unfold Returns
  refine ⟨?state, ?run, ?mailbox, ?finish⟩
  case run =>
    rw [show 13 = 8 + 5 from rfl, marked_prefix]
    conv_lhs => cbv
    simp only [hit, ite_true]
    conv_lhs => cbv
    rfl
  case mailbox =>
    simp only [afterRemoval, hit, ite_true]
    rfl
  case finish => conv_lhs => cbv

theorem source_arrived_skip (table : ssa.atoms.AtomTable) (ref : EntityId) (first : FullVal)
    (differs : first.exactEq (.int 7) = false) :
    Returns (sourceStep table) (initial 2 (.ref ref) (.arrived first)) 19
      [.evYield, .evRecv receiver (.int 7)] (.int 7) (afterRemoval first) := by
  unfold Returns
  refine ⟨?state, ?run, ?mailbox, ?finish⟩
  case run =>
    rw [show 19 = 14 + 5 from rfl, marked_prefix]
    conv_lhs => cbv
    simp only [differs, Bool.false_eq_true, ite_false]
    conv_lhs => cbv
    rfl
  case mailbox =>
    simp only [afterRemoval, differs, Bool.false_eq_true, ite_false]
    rfl
  case finish => conv_lhs => cbv

theorem source_unmarked (table : ssa.atoms.AtomTable) (input : FullVal) (notRef : referenceOf input = none)
    (scenario : Scenario) :
    Returns (sourceStep table) (initial 2 input scenario) 9 [.evRecv receiver (.int 7)]
      (.int 7) unmarkedRemoval := by
  unfold Returns
  refine ⟨?state, ?run, ?mailbox, ?finish⟩
  case run =>
    rw [show 9 = 4 + 5 from rfl, unmarked_prefix table input notRef]
    conv_lhs => cbv
    rfl
  case mailbox => rfl
  case finish => conv_lhs => cbv

end

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.MarkerReceive
