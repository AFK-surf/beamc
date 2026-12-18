import BeamcProofs.Sim.BeamToSsa.LiftNonTailListFixture
import BeamcProofs.Sim.BeamToSsa.LiftClosureTrace
import BeamcProofs.Sim.BeamToSsa.LiftSourceShadow

namespace BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.NonTailList

open Spec FullMachine BeamcCore.Lift

set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
set_option cbv.maxSteps 600000

private theorem source_some (table : ssa.atoms.AtomTable) :
    (LiftSourceNames.projectModules ClosureCall.linkage (planFromAtoms table) ClosureCall.literals).isSome = true := by
  with_unfolding_all rfl

def decoded (table : ssa.atoms.AtomTable) : LiftGuard.SourceProgram × LiftSourceNames.ModuleNames :=
  (LiftSourceNames.projectModules ClosureCall.linkage (planFromAtoms table) ClosureCall.literals).get (source_some table)

theorem source_projected (table : ssa.atoms.AtomTable) :
    LiftSourceNames.projectModules ClosureCall.linkage (planFromAtoms table) ClosureCall.literals = some (decoded table) :=
  (Option.some_get (source_some table)).symm

theorem source_entry (table : ssa.atoms.AtomTable) : (decoded table).1.tables.exports 31 32 1 = .function 2 := by
  have sp : (LiftGuard.projectSource ClosureCall.linkage beamModule (ClosureCall.literals 0)).isSome = true := by with_unfolding_all rfl
  refine (LiftSourceShadow.exports_single (mod := 31) (f := 32) (a := 1) (m := beamModule) (mc := moduleContext)
    (source_projected table) (by with_unfolding_all rfl) (by with_unfolding_all rfl) (by with_unfolding_all rfl)
    (by with_unfolding_all rfl) (Option.some_get sp).symm (by with_unfolding_all decide)
    (by with_unfolding_all decide) (LiftSourceShadow.bifShadowed_false (link := ClosureCall.linkage) (m := 31) (f := 32) (a := 1) (sm := "m") (sf := "f")
      (by with_unfolding_all rfl) (by with_unfolding_all rfl) (by decide +kernel) (by decide +kernel)
      (by decide) (by decide +kernel) (by decide +kernel))).trans ?_
  with_unfolding_all rfl

def sourceAllocate : LiftGuard.SourceInstruction := .reference (.jump 5)
def sourceSplit : LiftGuard.SourceInstruction := .data ⟨.splitCons, [.reg 0], [1024, 0]⟩
def sourceCall : LiftGuard.SourceInstruction := .reference (.callLocal 2 [.reg 0] (.keep 0))
def sourceTuple : LiftGuard.SourceInstruction := .reference (.exec .makeTuple [.reg 1024, .reg 0] [0])
def sourceDeallocate : LiftGuard.SourceInstruction := .reference (.jump 9)
def sourceRaise : LiftGuard.SourceInstruction := .raise (.tagged atomBadmatch (.reg 0))

private def sourceRows : Array LiftGuard.SourceInstruction :=
  let ret := LiftGuard.SourceInstruction.reference (.ret (.reg 0))
  #[.reference (.jump 1), .reference (.raise .error (.lit (.atom atomFunctionClause)) (.lit .nil)),
    .reference (.jump 3), .guard ⟨.nonemptyList, .reg 0, 10⟩, sourceAllocate, sourceSplit, sourceCall,
    sourceTuple, sourceDeallocate, ret, .reference (.jump 11), .guard ⟨.nil, .reg 0, 13⟩, ret,
    .reference (.jump 14), sourceRaise, .reference (.jump 16)]

private def sourceCode : LiftGuard.SourceProgram → Array LiftGuard.SourceInstruction
  | .reference p => (p.code 31).map .reference
  | .extended _ code => code 31

private theorem projected_rows (table : ssa.atoms.AtomTable) : sourceCode (decoded table).1 = sourceRows := by
  with_unfolding_all rfl

private theorem source_fetch (table : ssa.atoms.AtomTable) (pc : Nat) :
    (decoded table).1.fetch ⟨31, pc⟩ = sourceRows[pc]? := by
  rw [← projected_rows table]
  generalize (decoded table).1 = p
  cases p <;> simp [LiftGuard.SourceProgram.fetch, sourceCode]

theorem source_sites (table : ssa.atoms.AtomTable) :
    (decoded table).1.fetch ⟨31, 4⟩ = some sourceAllocate ∧
    (decoded table).1.fetch ⟨31, 5⟩ = some sourceSplit ∧
    (decoded table).1.fetch ⟨31, 6⟩ = some sourceCall ∧
    (decoded table).1.fetch ⟨31, 7⟩ = some sourceTuple ∧
    (decoded table).1.fetch ⟨31, 8⟩ = some sourceDeallocate ∧
    (decoded table).1.fetch ⟨31, 14⟩ = some sourceRaise :=
  ⟨source_fetch table 4, source_fetch table 5, source_fetch table 6, source_fetch table 7,
    source_fetch table 8, source_fetch table 14⟩

def inputValue (outer inner last : FullVal) : FullVal := .cons outer (.cons inner last)

def innerResult (value : FullVal) : FullVal := .tuple [value, .nil]
def answer (outer inner : FullVal) : FullVal := .tuple [outer, innerResult inner]

def initial (entry reds : Nat) (value : FullVal) : State Unit :=
  State.initial ⟨31, entry⟩ ⟨⟨0, 0, 1, 0⟩, reds, #[], {}, ()⟩ [value]

def returned (value : FullVal) : Trace × Option (Final ⊕ State Unit) :=
  ([.evReturn value], some (.inl (.returned value)))

def badmatch (value : FullVal) : Exception := ⟨.error, .tuple [.atom atomBadmatch, value], .nil⟩

def exited (value : FullVal) : Trace × Option (Final ⊕ State Unit) :=
  ([.evExit (badmatch value)], some (.inl (.exited (badmatch value))))

/-- The rows retain the resume point, saved value and return slots of each
continuation, from the innermost caller outward. -/
def savedRows (s : State Unit) (slot : Nat) : List (Point × Option FullVal × Nat × Option (List Nat)) :=
  s.stack.map fun frame => (frame.frame.point, frame.frame.regs slot, frame.dst, frame.workerDsts)

def resumed (s : State Unit) (pc savedSlot returnSlot : Nat) (saved value : FullVal) (depth : Nat) : Prop :=
  s.frame.point = ⟨31, pc⟩ ∧ s.frame.regs savedSlot = some saved ∧
    s.frame.regs returnSlot = some value ∧ s.stack.length = depth

abbrev Step := State Unit → TracedStep (State Unit)

def sourceStep (table : ssa.atoms.AtomTable) : Step := LiftGuard.sourceStep ClosureCall.runtime (decoded table).1

private def saved (head tail : FullVal) : Continuation :=
  let frame := (initial 7 0 (.cons head tail)).frame
  ⟨{ frame with regs := (frame.regs.write 1024 head).write 0 tail }, 0, none, none⟩

def sourceEntered (outer inner tail : FullVal) : State Unit :=
  { initial 2 8 tail with stack := [saved inner tail, saved outer (.cons inner tail)] }

def sourceLeafReturn (outer inner : FullVal) : State Unit :=
  let s := sourceEntered outer inner .nil
  let frame := (saved inner .nil).frame
  ⟨{ frame with regs := frame.regs.write 0 .nil }, [saved outer (.cons inner .nil)], s.process⟩

def sourceInnerReturn (outer inner : FullVal) : State Unit :=
  let s := sourceLeafReturn outer inner
  let frame := (saved outer (.cons inner .nil)).frame
  { s with frame := { frame with regs := frame.regs.write 0 (innerResult inner) }, stack := [] }

def sourceFault (outer inner : FullVal) (bad : Int) : State Unit :=
  (sourceEntered outer inner (.int bad)).atPc 14

section
private def sourceTables (table : ssa.atoms.AtomTable) : FullBeam.Program := (decoded table).1.tables
attribute [local cbv_opaque] sourceStep sourceTables

@[local cbv_eval] private theorem step_at_module (table : ssa.atoms.AtomTable)
    (pc : Nat) (regs : RegFile) (handlers : List Handler) (caught : Option (Handler × Exception))
    (stack : List Continuation) (process : Process Unit) :
    sourceStep table ⟨⟨⟨31, pc⟩, regs, handlers, caught⟩, stack, process⟩ =
    LiftGuard.sourceStep ClosureCall.runtime (.extended (sourceTables table) (fun _ => sourceRows))
      ⟨⟨⟨31, pc⟩, regs, handlers, caught⟩, stack, process⟩ := by
  obtain ⟨tables, code, h⟩ : ∃ tables code, (decoded table).1 = .extended tables code := ⟨_, _, rfl⟩
  have rows := source_fetch table pc
  rw [h] at rows
  change (code 31)[pc]? = sourceRows[pc]? at rows
  rw [sourceStep, sourceTables, h]
  simp only [LiftGuard.SourceProgram.tables, LiftGuard.sourceStep, State.currentModule, rows]

theorem source_calls (table : ssa.atoms.AtomTable) (outer inner tail : FullVal) (fuel : Nat) :
    TracedStep.run (sourceStep table) (fuel + 10) (initial 2 10 (inputValue outer inner tail)) =
      TracedStep.run (sourceStep table) fuel (sourceEntered outer inner tail) := by
  conv_lhs => cbv
  conv_rhs => cbv

private theorem source_ret_leaf (table : ssa.atoms.AtomTable) (outer inner : FullVal) (fuel : Nat) :
    TracedStep.run (sourceStep table) (fuel + 5) (sourceEntered outer inner .nil) =
      TracedStep.run (sourceStep table) fuel (sourceLeafReturn outer inner) := by
  conv_lhs => cbv
  conv_rhs => cbv

private theorem source_ret_inner (table : ssa.atoms.AtomTable) (outer inner : FullVal) (fuel : Nat) :
    TracedStep.run (sourceStep table) (fuel + 3) (sourceLeafReturn outer inner) =
      TracedStep.run (sourceStep table) fuel (sourceInnerReturn outer inner) := by
  conv_lhs => cbv
  conv_rhs => cbv

private theorem source_ret_outer (table : ssa.atoms.AtomTable) (outer inner : FullVal) :
    TracedStep.run (sourceStep table) 3 (sourceInnerReturn outer inner) = returned (answer outer inner) := by
  conv_lhs => cbv
  rfl

private theorem source_fault_prefix (table : ssa.atoms.AtomTable) (outer inner : FullVal) (bad : Int) (fuel : Nat) :
    TracedStep.run (sourceStep table) (fuel + 5) (sourceEntered outer inner (.int bad)) =
      TracedStep.run (sourceStep table) fuel (sourceFault outer inner bad) := by
  conv_lhs => cbv
  conv_rhs => cbv

private theorem source_unwind (table : ssa.atoms.AtomTable) (outer inner : FullVal) (bad : Int) :
    TracedStep.run (sourceStep table) 1 (sourceFault outer inner bad) = exited (.int bad) := by
  conv_lhs => cbv
  rfl

end

theorem source_returns (table : ssa.atoms.AtomTable) (outer inner : FullVal) :
    TracedStep.run (sourceStep table) 15 (initial 2 10 (inputValue outer inner .nil)) =
      ([], some (.inr (sourceLeafReturn outer inner))) ∧
    TracedStep.run (sourceStep table) 18 (initial 2 10 (inputValue outer inner .nil)) =
      ([], some (.inr (sourceInnerReturn outer inner))) ∧
    TracedStep.run (sourceStep table) 21 (initial 2 10 (inputValue outer inner .nil)) = returned (answer outer inner) :=
  ⟨(source_calls table outer inner .nil 5).trans (source_ret_leaf table outer inner 0),
    (source_calls table outer inner .nil 8).trans
      ((source_ret_leaf table outer inner 3).trans (source_ret_inner table outer inner 0)),
    (source_calls table outer inner .nil 11).trans
      ((source_ret_leaf table outer inner 6).trans
        ((source_ret_inner table outer inner 3).trans (source_ret_outer table outer inner)))⟩

theorem source_rejects (table : ssa.atoms.AtomTable) (outer inner : FullVal) (bad : Int) :
    TracedStep.run (sourceStep table) 15 (initial 2 10 (inputValue outer inner (.int bad))) =
      ([], some (.inr (sourceFault outer inner bad))) ∧
    TracedStep.run (sourceStep table) 16 (initial 2 10 (inputValue outer inner (.int bad))) = exited (.int bad) :=
  ⟨(source_calls table outer inner (.int bad) 5).trans (source_fault_prefix table outer inner bad 0),
    (source_calls table outer inner (.int bad) 6).trans
      ((source_fault_prefix table outer inner bad 1).trans (source_unwind table outer inner bad))⟩

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.NonTailList
