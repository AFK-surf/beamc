/-
Reading values of the extracted types back from JSON, in the shape `ToJson` gives them
(`LeanSource.lean`): the compiled program and the encoder's witness of a Rust run, for the runners
`DiffFuzzMain/OrchRunner.lean` and `DiffFuzzMain/ImageRunner.lean`. Executable only: nothing here is a proof.
-/
import BeamcProofs.DiffFuzz.F0Stages

open Lean Elab Command Aeneas Aeneas.Std
open BeamcProofs.DiffFuzz.LeanSource

namespace BeamcProofs.DiffFuzz.LeanSource

instance {ty : UScalarTy} : FromJson (UScalar ty) := ⟨fun j => do
  let n ← j.getNat?
  if n < 2 ^ ty.numBits then return ⟨BitVec.ofNat _ n⟩ else throw s!"{n} is out of range"⟩

instance {ty : IScalarTy} : FromJson (IScalar ty) := ⟨fun j => do
  let n ← j.getInt?
  if -2 ^ (ty.numBits - 1) ≤ n ∧ n < 2 ^ (ty.numBits - 1) then return ⟨BitVec.ofInt _ n⟩
  else throw s!"{n} is out of range"⟩

instance {α : Type} [FromJson α] : FromJson (alloc.vec.Vec α) := ⟨fun j => do
  let l ← (← j.getArr?).toList.mapM fromJson?
  if h : l.length ≤ Usize.max then return alloc.vec.Vec.from l h else throw "a vector is too long"⟩

/-- `derive_missing C T …` (`C` is `ToJson` or `FromJson`): `deriving instance C` for every extracted
inductive type the given types reach that has none yet, dependencies first (`derive_json_closure`
derives `ToJson` for all). -/
elab "derive_missing " cls:ident ids:ident* : command => do
  let env ← getEnv
  let c ← liftCoreM (realizeGlobalConstNoOverload cls)
  let roots ← ids.toList.mapM fun id => liftCoreM (realizeGlobalConstNoOverload id)
  for n in closure env roots do
    let some (.inductInfo i) := env.find? n | continue
    let has ← liftTermElabM do
      return (← Meta.synthInstance? (← Meta.mkAppM c #[mkConst n])).isSome
    if has then continue
    let idents := i.all.toArray.map fun m => mkIdent (`_root_ ++ m)
    if c == ``Lean.ToJson then elabCommand (← `(deriving instance Lean.ToJson for $idents,*))
    else elabCommand (← `(deriving instance Lean.FromJson for $idents,*))

end BeamcProofs.DiffFuzz.LeanSource

derive_missing Lean.ToJson BeamcCore.Verify.encode.CompiledProgram

derive_missing Lean.FromJson BeamcCore.Verify.encode.CompiledProgram BeamcCore.Verify.encode.EncodeWitness
