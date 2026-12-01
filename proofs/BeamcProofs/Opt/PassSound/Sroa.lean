/-
Scalar replacement of a freshly constructed tuple at the return boundary.
A result projection reads a particular component of that tuple. Scalar callers
bind the corresponding return value directly.
-/
import BeamcProofs.Spec.SsaSpec

namespace BeamcProofs.Opt.PassSound.Sroa

open BeamcProofs.Spec

abbrev Projection := Ssa.ValId × Nat

def projectTuple (tuple : Ssa.ValId) :
    List Projection → Ssa.Env → Option Ssa.Env
  | [], env => some env
  | (dst, index) :: rest, env => do
    let .tuple vals ← env tuple | none
    let v ← vals[index]?
    projectTuple tuple rest (Ssa.setV env dst v)

def readComponents (vals : List Val) : List Projection → Option (List Val)
  | [] => some []
  | (_, index) :: rest => do
    let v ← vals[index]?
    let vs ← readComponents vals rest
    pure (v :: vs)

theorem projectTuple_scalar {tuple : Ssa.ValId} {vals : List Val} {env : Ssa.Env}
    {uses : List Projection} (ht : env tuple = some (.tuple vals))
    (hfresh : ∀ use ∈ uses, use.1 ≠ tuple) :
    projectTuple tuple uses env =
      (readComponents vals uses).bind (Ssa.setVs env (uses.map Prod.fst)) := by
  induction uses generalizing env with
  | nil => rfl
  | cons use rest ih =>
    obtain ⟨dst, index⟩ := use
    have hne : tuple ≠ dst := Ne.symm (hfresh (dst, index) (by simp))
    cases hi : vals[index]? with
    | none => simp [projectTuple, ht, readComponents, hi]
    | some v =>
      have hkeep : Ssa.setV env dst v tuple = some (.tuple vals) := by
        simp [Ssa.setV, hne, ht]
      have hf : ∀ use ∈ rest, use.1 ≠ tuple :=
        fun use hu => hfresh use (List.mem_cons_of_mem _ hu)
      simp [projectTuple, ht, readComponents, hi, ih hkeep hf]
      cases readComponents vals rest <;> rfl

/-- Fresh tuple construction followed by an individual projection agrees with
returning the selected component. The extra tuple slot may remain in the boxed
execution's environment. -/
theorem tupleGet_fresh {p : Ssa.Program} {s : Ssa.State} {tuple dst : Ssa.ValId}
    {elems : List Ssa.ValId} {vals : List Val} {idx : Nat} {v : Val}
    (hread : Ssa.getVs s.env elems = some vals) (hidx : vals[idx]? = some v) :
    Ssa.stepInstr p s (.makeTuple tuple elems) = .next none
      { s with ip := s.ip + 1, env := Ssa.setV s.env tuple (.tuple vals) } ∧
    Ssa.stepInstr p { s with ip := s.ip + 1, env := Ssa.setV s.env tuple (.tuple vals) }
        (.tupleGet dst tuple idx) = .next none
      { s with ip := s.ip + 1 + 1, env := Ssa.setV (Ssa.setV s.env tuple (.tuple vals)) dst v } := by
  simp [Ssa.stepInstr, Ssa.setDst, hread, hidx, Ssa.setV]

private def boxedPair (index : Nat) : Ssa.Program :=
  ⟨#[⟨#[⟨[], [.callDirect [2] 1 [0, 1] none, .tupleGet 3 2 index], .ret [3]⟩]⟩,
      ⟨#[⟨[0, 1], [.makeTuple 2 [0, 1]], .ret [2]⟩]⟩], fun _ _ => none⟩

private def scalarPair (index : Nat) : Ssa.Program :=
  ⟨#[⟨#[⟨[], [.callDirect [2, 3] 1 [0, 1] none], .ret [2 + index]⟩]⟩,
      ⟨#[⟨[0, 1], [], .ret [0, 1]⟩]⟩], fun _ _ => none⟩

/-- Complete execution of an internal caller and its two-result worker, for
arbitrary field values and either projection. The optimized caller receives the
same values through the multi-result convention. -/
theorem scalar_pair_call (left right : Val) (reds : Nat) (second : Bool) :
    let env := Ssa.setV (Ssa.setV (fun _ => none) 0 left) 1 right
    let entry : Ssa.State := ⟨0, 0, 0, env, [], reds⟩
    let index := if second then 1 else 0
    let result := if second then right else left
    Ssa.runSsa (boxedPair index) 5 entry = ([], some (.inl (.val result))) ∧
    Ssa.runSsa (scalarPair index) 3 entry = ([], some (.inl (.val result))) := by
  cases second <;> exact ⟨rfl, rfl⟩

end BeamcProofs.Opt.PassSound.Sroa
