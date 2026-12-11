import BeamcProofs.Sim.BeamToSsa.LiftMapMultiFixture
import BeamcProofs.Sim.BeamToSsa.LiftClosureTrace

namespace BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.MapMulti

open Spec FullMachine

set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

abbrev Bindings := List (FullVal × FullVal)
abbrev Step := State Unit → TracedStep (State Unit)
abbrev Run := Trace × Option (Final ⊕ State Unit)

def initial (pc : Nat) (input key value probe : FullVal) : State Unit :=
  State.initial ⟨31, pc⟩ ⟨⟨0, 0, 1, 0⟩, 10, #[], {}, ()⟩ [input, key, value, probe]

def returned (value : FullVal) : Run :=
  ([.evReturn value], some (.inl (.returned value)))

def badmap (input : FullVal) : Exception := ⟨.error, .tuple [.atom atomBadmap, input], .nil⟩

def rejected (input : FullVal) : Run :=
  ([.evExit (badmap input)], some (.inl (.exited (badmap input))))

def isMap : FullVal → Bool
  | .map _ => true
  | _ => false

theorem eval_map_guard (process : Process Unit) (input : FullVal) :
    Prim.eval ClosureCall.runtime 31 process .hasMapFields [input] =
      if isMap input then .values [] process else .failed ⟨.error, .atom atomBadarg, .nil⟩ process := by
  cases input <;> rfl

theorem target_map_test (process : Process Unit) (input : FullVal) :
    LiftSsaExt.Primitive.eval ClosureCall.runtime 31 process .isMap [input] =
      .values [.bool (isMap input)] process := by
  cases input <;> rfl

/-- Read the updated bindings from the process-independent map primitive. -/
def updated (entries : Bindings) (key value : FullVal) : Bindings :=
  match Prim.eval ClosureCall.runtime 31 (initial 0 .nil .nil .nil .nil).process
      .putMapAssoc [.map entries, key, value] with
  | .values [.map bindings] _ _ => bindings
  | _ => []

theorem eval_put (process : Process Unit) (entries : Bindings) (key value : FullVal) :
    Prim.eval ClosureCall.runtime 31 process .putMapAssoc [.map entries, key, value] =
      .values [.map (updated entries key value)] process := by
  with_unfolding_all rfl

theorem creates (key value : FullVal) : updated [] key value = [(key, value)] := by
  with_unfolding_all rfl

section
attribute [local cbv_opaque] FullVal.exactEq

theorem replaces (tail : Bindings) (oldKey oldValue key value : FullVal)
    (equal : oldKey.exactEq key = true) :
    updated ((oldKey, oldValue) :: tail) key value = (oldKey, value) :: tail := by
  unfold updated
  conv_lhs => cbv
  simp [equal]
  -- the key is bound, so `put_map` replaces in place
  conv_lhs => cbv
  simp [equal]

end

def lookup (entries : Bindings) (key : FullVal) : Option FullVal :=
  entries.findSome? fun (candidate, value) => if candidate.exactEq key then some value else none

def lookupBoth (entries : Bindings) (key probe : FullVal) : Option (List FullVal) :=
  [key, probe].mapM (lookup entries)

theorem eval_get (process : Process Unit) (entries : Bindings) (key probe : FullVal) :
    Prim.eval ClosureCall.runtime 31 process .getMapElements [.map entries, key, probe] =
      match lookupBoth entries key probe with
      | some values => .values values process
      | none => .failed ⟨.error, .atom atomBadarg, .nil⟩ process := by
  with_unfolding_all rfl

theorem eval_tuple (process : Process Unit) (values : List FullVal) :
    Prim.eval ClosureCall.runtime 31 process .makeTuple values = .values [.tuple values] process := rfl

theorem eval_reject (process : Process Unit) (input key value : FullVal) (nonMap : isMap input = false) :
    Prim.eval ClosureCall.runtime 31 process .putMapAssoc [input, key, value] =
      .failed (badmap input) process := by
  cases input <;> first | contradiction | rfl

def expected (entries : Bindings) (key value probe : FullVal) : FullVal :=
  let result := updated entries key value
  match lookupBoth result key probe with
  | some values => .tuple (values ++ [.map result])
  | none => .tuple [.map entries, .map result]

theorem lookupCases (entries : Bindings) (key probe : FullVal) :
    lookupBoth entries key probe = none ∨
      ∃ first second, lookupBoth entries key probe = some [first, second] := by
  cases first : lookup entries key <;> cases second : lookup entries probe <;>
    simp [lookupBoth, List.mapM, List.mapM.loop, first, second]

/-- A checkpoint records a program counter and the observable register slots. -/
def At (step : Step) (fuel pc : Nat) (state : State Unit)
    (slots : List (Nat × Option FullVal)) : Prop :=
  ∃ after, TracedStep.run step fuel state = ([], some (.inr after)) ∧
    after.frame.point = ⟨31, pc⟩ ∧ slots.map (fun row => after.frame.regs row.1) = slots.map Prod.snd

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.MapMulti
