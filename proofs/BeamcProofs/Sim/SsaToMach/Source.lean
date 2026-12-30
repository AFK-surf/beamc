/- Interpret normalized instruction effects back in the source environment. -/
import BeamcProofs.Sim.SsaToMach.Eval

namespace BeamcProofs.Sim.SsaToMach

open BeamcProofs.Spec

def sourceEnter (p : Ssa.Program) (s : Ssa.State) (f : Ssa.FuncId) (vs : List Val)
    (resume : Option (List Ssa.ValId × Option Ssa.BlockId)) : Ssa.StepRes :=
  match (Ssa.blockOf p f 0).bind (fun b => Ssa.setVs (fun _ => none) b.params vs) with
  | none => .stuck
  | some env =>
    let stack := match resume with
      | none => s.stack
      | some (ds, hx) => ⟨s.func, s.block, s.ip + 1, s.env, ds, hx⟩ :: s.stack
    .next none ⟨f, 0, 0, env, stack, s.reds⟩

def sourceLeave (s : Ssa.State) (vs : List Val) : Ssa.StepRes :=
  match s.stack with
  | [] => match vs with
    | [v] => .done (.val v)
    | _ => .stuck
  | f :: fs =>
    match Ssa.setVs f.env f.dsts vs with
    | none => .stuck
    | some env => .next none ⟨f.func, f.block, f.ip, env, fs, s.reds⟩

def sourceExecute (p : Ssa.Program) (s : Ssa.State) : Except Nat (Action Nat) → Ssa.StepRes
  | .error cost => Ssa.stepInstr p s (.redsCheck cost)
  | .ok (.write ds vs) =>
    match Ssa.setVs s.env ds vs with
    | none => .stuck
    | some env => .next none { s with ip := s.ip + 1, env }
  | .ok (.jump b vs) => Ssa.enterBlock p s b vs
  | .ok (.call f vs r) => sourceEnter p s f vs r
  | .ok (.ret vs) => sourceLeave s vs
  | .ok (.raise cls reason) => Ssa.propagate p s cls reason
  | .ok .stuck => .stuck

end BeamcProofs.Sim.SsaToMach
