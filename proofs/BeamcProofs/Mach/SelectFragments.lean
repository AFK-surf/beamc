import BeamcProofs.Mach.SelectRefinement

namespace BeamcProofs.Mach.SelectRefinement

open Aeneas Aeneas.Std Result
open BeamcCore.Mach BeamcCore.Opt beamc_core
open BeamcProofs.Sim (MState MachStep IsGpr machLTS effOp)
open BeamcProofs.Spec.Mach (Star)
open BeamcProofs.Ssa (bind_eq_ok push_ok)

/-- The register, memory and untaken-guard cases used by the selector's local
    hot fragments. Each such operation advances by one Mach instruction. -/
def FallsThrough (m : MState) : mach.MachOp → Prop
  | .MovRR d s | .AluRR _ d s | .CmpRR d s
  | .Load d s _ | .Store d s _ | .Lea d s _ => IsGpr d ∧ IsGpr s
  | .MovRI d _ | .AluRI _ d _ | .CmpRI d _ | .Shift _ d _ => IsGpr d
  | .SetCC cc dst => IsGpr dst ∧ (m.condition cc).isSome
  | .Jcc cc _ => m.condition cc = some false
  | .Label _ => True
  | _ => False

theorem fallsThrough_step {code : List mach.MachOp} {m : MState} {op : mach.MachOp}
    (atOp : code[m.pc]? = some op) (h : FallsThrough m op) :
    MachStep code m (effOp op m).adv := by
  cases op <;> simp only [FallsThrough] at h
  case SetCC cc dst =>
    obtain ⟨reg, cond⟩ := h
    cases test : m.condition cc with
    | none => simp [test] at cond
    | some result =>
      simpa [effOp, test] using MachStep.setCC atOp reg test
  all_goals
    first
    | exact MachStep.movRR atOp h.1 h.2
    | exact MachStep.movRI atOp h
    | exact MachStep.aluRR atOp h.1 h.2
    | exact MachStep.aluRI atOp h
    | exact MachStep.cmpRR atOp h.1 h.2
    | exact MachStep.cmpRI atOp h
    | exact MachStep.shift atOp h
    | exact MachStep.load atOp h.1 h.2
    | exact MachStep.store atOp h.1 h.2
    | exact MachStep.lea atOp h.1 h.2
    | exact MachStep.jccNot atOp h
    | exact MachStep.label atOp

def fragmentState (m : MState) (ops : List mach.MachOp) : MState :=
  ops.foldl (fun st op => (effOp op st).adv) m

def FragmentFallsThrough (m : MState) : List mach.MachOp → Prop
  | [] => True
  | op :: rest => FallsThrough m op ∧ FragmentFallsThrough (effOp op m).adv rest

theorem fallthrough_fragment {code first ops rest : List mach.MachOp} {m : MState}
    (rows : code = first ++ ops ++ rest) (entry : m.pc = first.length)
    (valid : FragmentFallsThrough m ops) :
    Star (machLTS code) m [] (fragmentState m ops) ∧
      (fragmentState m ops).pc = first.length + ops.length := by
  induction ops generalizing m first with
  | nil => exact ⟨.refl _, by simpa [fragmentState] using entry⟩
  | cons op tail ih =>
    have atOp : code[m.pc]? = some op := by rw [entry, rows]; simp
    obtain ⟨step, validTail⟩ := valid
    let next := (effOp op m).adv
    have atNext : next.pc = (first ++ [op]).length := by
      simp [next, MState.adv, entry]
    have codeTail : code = (first ++ [op]) ++ tail ++ rest := by
      simpa only [List.append_assoc, List.singleton_append] using rows
    obtain ⟨run, pc⟩ := ih codeTail atNext validTail
    exact ⟨Star.step (e := none) ⟨rfl, fallsThrough_step atOp step⟩ run,
      by simpa [fragmentState, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using pc⟩

/-- Execute an emitted suffix through its exact final instruction boundary. -/
theorem fallthrough_emitted_suffix {code previous ops : List mach.MachOp} {m : MState}
    (rows : code = previous ++ ops) (entry : m.pc = previous.length)
    (valid : FragmentFallsThrough m ops) :
    Star (machLTS code) m [] (fragmentState m ops) ∧
      (fragmentState m ops).pc = code.length := by
  obtain ⟨steps, atEnd⟩ := fallthrough_fragment (rest := []) (by simpa using rows) entry valid
  exact ⟨steps, by simpa [rows] using atEnd⟩

def registerCopyOps (src dst : U8) : List mach.MachOp :=
  if src = dst then [] else [.MovRR dst src]

def putOps (whereTo : mach.MLoc) (sp src : U8) : List mach.MachOp :=
  match whereTo with
  | .Reg dst => registerCopyOps src dst
  | .Slot offset => [.Store src sp offset]
  | _ => []

/-- The production writeback appends exactly the register copy or spill store. -/
theorem put_hot_append
    {s out : mach.Sel} {dst : ssa.ValId} {src : U8} {place : mach.MLoc}
    (hot : s.in_cold = false) (loc : mach.vloc s dst = ok (.Ok place))
    (run : mach.put s dst src = ok (.Ok (), out)) :
    out.ops.val = s.ops.val ++ putOps place s.ri.sp src := by
  rw [mach.put, loc, bind_ok] at run
  change Std.bind (ok (core.ops.control_flow.ControlFlow.Continue place)) _ = _ at run
  rw [bind_ok] at run
  simp only [hot, Bool.false_eq_true, ite_false] at run
  obtain ⟨⟨result, ops⟩, write, run⟩ := (bind_eq_ok _ _ _).mp run
  cases Result.ok_injective run
  cases place with
  | Reg d =>
    unfold mach.put_location_into at write
    by_cases same : src = d
    · subst d
      have check : (src != src) = false := by simp
      simp only [check, Bool.false_eq_true, ite_false] at write
      cases Result.ok_injective write
      simp [putOps, registerCopyOps]
    · have check : (d != src) = true := by
        simpa using (fun h : d.val = src.val => same (UScalar.eq_of_val_eq h).symm)
      simp only [check, ite_true] at write
      obtain ⟨ops', push, heq⟩ := (bind_eq_ok _ _ _).mp write
      cases Result.ok_injective heq
      simpa only [putOps, registerCopyOps, same, ite_false] using
        push_ok s.ops (.MovRR d src) ops push
  | Slot offset =>
    unfold mach.put_location_into at write
    obtain ⟨_, push, heq⟩ := (bind_eq_ok _ _ _).mp write
    cases Result.ok_injective heq
    exact push_ok s.ops (.Store src s.ri.sp offset) ops push
  | Ctx offset | XExtra offset =>
    unfold mach.put_location_into at write
    obtain ⟨_, _, heq⟩ := (bind_eq_ok _ _ _).mp write
    cases Result.ok_injective heq

/-- Successful writes preserve the hot/cold selection mode. -/
theorem put_hot_mode {s out : mach.Sel} {dst : ssa.ValId} {src : U8} {place : mach.MLoc}
    (hot : s.in_cold = false) (loc : mach.vloc s dst = ok (.Ok place))
    (run : mach.put s dst src = ok (.Ok (), out)) :
    out.in_cold = false := by
  rw [mach.put, loc, bind_ok] at run
  change Std.bind (ok (core.ops.control_flow.ControlFlow.Continue place)) _ = _ at run
  rw [bind_ok] at run
  simp only [hot, Bool.false_eq_true, ite_false] at run
  obtain ⟨⟨_, _⟩, _, finish⟩ := (bind_eq_ok _ _ _).mp run
  cases Result.ok_injective finish
  rfl

end BeamcProofs.Mach.SelectRefinement
