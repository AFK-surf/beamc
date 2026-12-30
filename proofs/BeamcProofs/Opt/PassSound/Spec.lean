/-
The arithmetic and replay argument of checked I64 loop versioning. The state of
this model is one loop-carried integer and a reductions budget. The slow path
restarts the failing iteration from its checkpoint, charging it again.
-/
import BeamcProofs.Spec.SsaSpec

namespace BeamcProofs.Opt.PassSound.SpecLoop

inductive Op where
  | add | sub | mul

def Op.eval : Op → Int → Int → Int
  | .add => (· + ·)
  | .sub => (· - ·)
  | .mul => (· * ·)

def fitsI64 (n : Int) : Bool :=
  decide (-(2 ^ 63 : Int) ≤ n ∧ n < (2 ^ 63 : Int))

def checkedI64 (op : Op) (lhs rhs : Int) : Option Int :=
  let n := op.eval lhs rhs
  if fitsI64 n then some n else none

theorem checkedI64_exact {op : Op} {lhs rhs result : Int}
    (h : checkedI64 op lhs rhs = some result) :
    result = op.eval lhs rhs ∧ fitsI64 result = true := by
  simp only [checkedI64] at h
  split at h
  · obtain rfl := Option.some.inj h
    exact ⟨rfl, by assumption⟩
  · cases h

theorem checkedI64_overflow (op : Op) (lhs rhs : Int) :
    checkedI64 op lhs rhs = none ↔ ¬ (-(2 ^ 63 : Int) ≤ op.eval lhs rhs ∧
      op.eval lhs rhs < (2 ^ 63 : Int)) := by
  simp [checkedI64, fitsI64]

structure State where
  acc : Int
  reds : Nat
  deriving Repr

def charge (cost reds : Nat) : Nat :=
  if reds < cost then BeamcProofs.Spec.Ssa.stepInstr.contextRedsSsa - cost else reds - cost

def genericStep (op : Op) (cost : Nat) (s : State) (arg : Int) : State :=
  ⟨op.eval s.acc arg, charge cost s.reds⟩

def runGeneric (op : Op) (cost : Nat) : List Int → State → State
  | [], s => s
  | arg :: args, s => runGeneric op cost args (genericStep op cost s arg)

def runVersioned (op : Op) (cost : Nat) : List Int → State → State
  | [], s => s
  | arg :: args, s =>
    let charged := charge cost s.reds
    match checkedI64 op s.acc arg with
    | some acc => runVersioned op cost args ⟨acc, charged⟩
    | none => runGeneric op cost (arg :: args) { s with reds := charged }

theorem runGeneric_acc (op : Op) (cost : Nat) (args : List Int) (s : State) :
    (runGeneric op cost args s).acc = args.foldl op.eval s.acc := by
  induction args generalizing s with
  | nil => rfl
  | cons arg args ih =>
    rw [runGeneric, ih]
    rfl

/-- The overflow path replays the original operation on the original accumulator.
Only the reductions budget can differ due to charging the replayed iteration. -/
theorem runVersioned_acc (op : Op) (cost : Nat) (args : List Int) (s : State) :
    (runVersioned op cost args s).acc = (runGeneric op cost args s).acc := by
  induction args generalizing s with
  | nil => rfl
  | cons arg args ih =>
    unfold runVersioned
    split
    · rename_i result hresult
      rw [(checkedI64_exact hresult).1, ih]
      rfl
    · rw [runGeneric_acc, runGeneric_acc]

/-- With a positive charge at each iteration, no run of more than the current
budget divided by the per-iteration charge can proceed without a yield. -/
def noYield (cost : Nat) : Nat → Nat → Prop
  | 0, _ => True
  | n + 1, reds => cost ≤ reds ∧ noYield cost n (reds - cost)

theorem noYield_iff (cost count reds : Nat) :
    noYield cost count reds ↔ count * cost ≤ reds := by
  induction count generalizing reds with
  | zero => simp [noYield]
  | succ count ih => simp only [noYield, ih, Nat.succ_mul]; omega

theorem noYield_bound {cost count reds : Nat} (hcost : 0 < cost)
    (h : noYield cost count reds) : count ≤ reds := by
  have hm := (noYield_iff cost count reds).mp h
  have hk := Nat.mul_le_mul_left count hcost
  simpa using Nat.le_trans hk hm

end BeamcProofs.Opt.PassSound.SpecLoop
