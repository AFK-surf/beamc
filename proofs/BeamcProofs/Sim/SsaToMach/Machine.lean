/- An allocated machine state: physical locations, continuation frames and the pinned counter. -/
import BeamcProofs.Sim.SsaToMach.Eval

namespace BeamcProofs.Sim.SsaToMach

open BeamcProofs.Spec
open BeamcProofs.Spec.Mach (Loc Obs LTS)

structure Frame where
  resume : Point
  bank : Bank Loc
  dsts : List Loc
  exc : Option Ssa.BlockId

structure State where
  point : Point
  bank : Bank Loc
  stack : List Frame
  redsLeft : Nat

inductive Result where
  | next (localStep : Bool) (ev : Option Ssa.Event) (state : State)
  | done (outcome : Outcome)
  | stuck

def toObs (e : Option Ssa.Event) : Option Obs := e.map fun _ => .yield

def jump (p : Program) (s : State) (b : Ssa.BlockId) (vs : List Val) (localStep : Bool) : Result :=
  match (p.params s.point.func b).bind (fun ds => writeMany s.bank ds vs) with
  | none => .stuck
  | some bank => .next localStep none { s with point := ⟨s.point.func, b, 0⟩, bank }

def unwind (p : Program) (reds : Nat) (cls : ExcClass) (v : Val) : List Frame → Result
  | [] => .done (.exc cls v)
  | f :: fs =>
    match f.exc with
    | none => unwind p reds cls v fs
    | some b => jump p ⟨f.resume, f.bank, fs, reds⟩ b [.atom cls.code, v] false

def enter (p : Program) (s : State) (f : Ssa.FuncId) (vs : List Val)
    (resume : Option (List Loc × Option Ssa.BlockId)) : Result :=
  match (p.params f 0).bind (fun ds => writeMany (fun _ => none) ds vs) with
  | none => .stuck
  | some bank =>
    let stack := match resume with
      | none => s.stack
      | some (ds, exc) => ⟨s.point.next, s.bank, ds, exc⟩ :: s.stack
    .next false none ⟨⟨f, 0, 0⟩, bank, stack, s.redsLeft⟩

def leave (s : State) (vs : List Val) : Result :=
  match s.stack with
  | [] => match vs with
    | [v] => .done (.val v)
    | _ => .stuck
  | f :: fs =>
    match writeMany f.bank f.dsts vs with
    | none => .stuck
    | some bank => .next false none ⟨f.resume, bank, fs, s.redsLeft⟩

def execute (p : Program) (s : State) : Except Nat (Action Loc) → Result
  | .error cost =>
    if s.redsLeft < cost then
      .next true (some .yield) { s with point := s.point.next, redsLeft := 4000 - cost }
    else
      .next true none { s with point := s.point.next, redsLeft := s.redsLeft - cost }
  | .ok (.write ds vs) =>
    match writeMany s.bank ds vs with
    | none => .stuck
    | some bank => .next true none { s with point := s.point.next, bank }
  | .ok (.jump b vs) => jump p s b vs true
  | .ok (.call f vs r) => enter p s f vs r
  | .ok (.ret vs) => leave s vs
  | .ok (.raise cls reason) => unwind p s.redsLeft cls reason s.stack
  | .ok .stuck => .stuck

def stepMach (p : Program) (s : State) : Result :=
  (p.code s.point).elim .stuck (fun c => execute p s (eval s.bank c))

def machLTS (p : Program) : LTS where
  St := State
  step s e s' := ∃ localStep ev, stepMach p s = .next localStep ev s' ∧ e = toObs ev
  final s o := stepMach p s = .done o

/-- The lowered jump performs the same two-phase move as the standalone move schedule. -/
theorem jump_parallelMove {p : Program} {s : State} {b : Nat} {as ds : List Loc}
    (hp : p.code s.point = some (.jump b as)) (hd : p.params s.point.func b = some ds) :
    stepMach p s =
      (parallelMove s.bank s.bank as ds).elim .stuck fun bank =>
        .next true none { s with point := ⟨s.point.func, b, 0⟩, bank } := by
  simp only [stepMach, hp, Option.elim_some, eval, takeEdge, parallelMove]
  cases readMany s.bank as with
  | none => rfl
  | some vs =>
    simp only [Option.elim_some, Option.bind_some, execute, jump, hd]
    cases writeMany s.bank ds vs <;> rfl

end BeamcProofs.Sim.SsaToMach
