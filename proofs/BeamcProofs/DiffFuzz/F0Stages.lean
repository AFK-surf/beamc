/-
The F0 sample's stages, computed by running the extracted stage functions of
`compile_program_with` (certified build) outside the kernel: used by
`DiffFuzzMain/F0RunData.lean` (generates `Top/F0/RunData.lean`) and
`DiffFuzzMain/F0RunDataCheck.lean` (checks the generated values against a fresh run).
Executable only; nothing here is a proof.

Each stage is exactly the `CompileSpec` step it instantiates: `decode_module` of each raw module,
`take_reflection_chunks` (`stripReflection`), `lift_program`, the certified optimizer step
(`wf::check_program`, then the identity), `lower_program` and
`select_and_validate_with_external` with `extra` (the non-extracted `extra_external`, from the
Rust run).
-/
import BeamcProofs.Top.Pipeline
import BeamcProofs.DiffFuzz.LeanSource

open Lean Meta Aeneas Aeneas.Std
open BeamcProofs.DiffFuzz.LeanSource

derive_json_closure BeamcProofs.Top.Stages BeamcCore.Opt.witness.ProgramWitness

namespace BeamcProofs.DiffFuzz.F0Stages

def witness : BeamcCore.Opt.witness.ProgramWitness :=
  { type_hints := alloc.vec.Vec.new _, inline_sites := alloc.vec.Vec.new _,
    escape_hints := alloc.vec.Vec.new _, regalloc := alloc.vec.Vec.new _,
    value_facts := alloc.vec.Vec.new _, sroa_returns := alloc.vec.Vec.new _,
    noescape_params := alloc.vec.Vec.new _ }

def slice {α : Type} (l : List α) : Slice α :=
  if h : l.length ≤ Usize.max then Slice.from l h else Slice.from [] (by simp)

def vec {α : Type} (l : List α) : alloc.vec.Vec α :=
  if h : l.length ≤ Usize.max then alloc.vec.Vec.from l h else alloc.vec.Vec.from [] (by simp)

def ok? {α E : Type} (what : String) :
    Result (core.result.Result α E) → Except String α
  | r => match r.match with
    | .ok (.Ok a) => .ok a
    | .ok (.Err _) => .error s!"{what}: Err"
    | .vis _ _ => .error s!"{what}: fail"
    | .div => .error s!"{what}: div"

/-- The stages of the certified build on `raw`, as `CompileSpec` states them. -/
def stages (target : BeamcCore.Opt.Target) (raw : List (Slice Std.U8)) (extra : List Nat) :
    Except String BeamcProofs.Top.Stages := do
  let modules ← raw.mapM fun r => do
    let m ← ok? "decode_module" (beamc_core.beam.decode_module r)
    match (BeamcCore.Reflect.beam.take_reflection_chunks m).match with
    | .ok (_, m') => pure m'
    | _ => throw "take_reflection_chunks"
  let beam : BeamcCore.Lift.beam.BeamProgram := { modules := vec modules }
  let core ← ok? "lift_program" (BeamcCore.Lift.ssa.program.lift_program beam)
  let _ ← ok? "wf.check_program" (BeamcCore.Orch.opt.wf.check_program core)
  let optimized := core
  let low ← ok? "lower_program" (BeamcCore.LowerRt.lower_rt.lower_program optimized target)
  let extraS : Slice BeamcCore.Opt.ssa.FuncId := slice (extra.map fun n => (⟨BitVec.ofNat _ n⟩ : Std.U32))
  let mach ← ok? "select_and_validate_with_external"
    (BeamcCore.Mach.mach.select_and_validate_with_external low target witness.regalloc.deref extraS)
  return { modules, beam, core, optimized, low, mach }

/-- The functions the program imports, as atom ids of the lifted program's atom table: each
module's `ImpT` entries, resolved through that module's own atom table. A one-module program
calls nothing it defines through `ImpT`, so these are its external calls (the linkage's
builtins). -/
def imports (st : BeamcProofs.Top.Stages) : List (Nat × Nat × Nat) :=
  let names := st.core.atom_table.val
  st.modules.flatMap fun m => m.imports.val.filterMap fun i => do
    let mn ← m.atoms.val[i.mod_atom.val]?
    let fn ← m.atoms.val[i.fun_atom.val]?
    let mi ← names.idxOf? mn
    let fi ← names.idxOf? fn
    pure (mi, fi, i.arity.val)

def readRaw (path : String) : IO (Slice Std.U8) := do
  let b ← IO.FS.readBinFile path
  return slice (b.toList.map fun x => (⟨BitVec.ofNat _ x.toNat⟩ : Std.U8))

end BeamcProofs.DiffFuzz.F0Stages
