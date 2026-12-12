/-
The F0 sample's stages, computed by running the extracted stage functions of
`compile_program_with` (certified build) outside the kernel: used by
`DiffFuzzMain/F0RunData.lean` (generates `Top/F0/RunData.lean`) and
`DiffFuzzMain/F0RunDataCheck.lean` (checks the generated values against a fresh run).
Executable only; nothing here is a proof.

Each stage is exactly the `CompileSpec` step it instantiates: `decode_module` of each raw module,
`take_reflection_chunks` (`stripReflection`), `lift_program`, the certified optimizer step
(`wf::check_program`, then the identity, or `optimize_certified` when the mode sets
`CERTIFIED_OPT`), `lower_program_mode` in the certified mode, the
re-check of the lowered program (`recheck_lowered`) and
`select_and_validate_with_external` with `extra` (the non-extracted `extra_external`, from the
Rust run).
-/
import BeamcProofs.Top.Pipeline
import BeamcProofs.DiffFuzz.LeanSource
import BeamcCore.Verify.Types

open Lean Meta Aeneas Aeneas.Std
open BeamcProofs.DiffFuzz.LeanSource

derive_json_closure BeamcProofs.Top.Stages BeamcCore.Opt.witness.ProgramWitness
  BeamcCore.Lift.ssa.program.LiftPlan
  BeamcCore.Verify.encode.verify.Step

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
  let optimized ← if BeamcProofs.Top.certifiedOpt BeamcProofs.Top.certifiedMode then
      ok? "optimize_certified" (BeamcCore.Orch.opt.optimize_certified core witness)
    else pure core
  let low ← ok? "lower_program_mode"
    (BeamcCore.LowerRt.lower_rt.lower_program_mode optimized target BeamcProofs.Top.certifiedMode)
  let _ ← ok? "recheck_lowered" (BeamcCore.Orch.recheck_lowered low)
  let extraS : Slice BeamcCore.Opt.ssa.FuncId := slice (extra.map fun n => (⟨BitVec.ofNat _ n⟩ : Std.U32))
  let mach ← ok? "select_and_validate_with_external"
    (BeamcCore.Mach.mach.select_and_validate_with_external low target witness.regalloc.deref extraS)
  return { modules, beam, core, optimized, low, mach }

/-- `lift_prepare` of the stages' BEAM program: the plan `lift_program` lifts from (the extracted
function, as `lift_program` calls it). -/
def plan (st : BeamcProofs.Top.Stages) : Except String BeamcCore.Lift.ssa.program.LiftPlan :=
  ok? "lift_prepare" (BeamcCore.Lift.ssa.program.lift_prepare st.beam)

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

/-! ## The Rust run (`tests/fixtures/f0/f0-trace.txt`): the parts that are not extracted -/

abbrev Step := BeamcCore.Verify.encode.verify.Step

def readTrace : IO (List String) := do
  return (← IO.FS.lines ((← IO.getEnv "F0_TRACE").getD "../tests/fixtures/f0/f0-trace.txt")).toList

/-- `EXTRA`: `extra_external`. -/
def traceExtra (trace : List String) : List Nat :=
  match trace.find? (·.startsWith "EXTRA") with
  | some l => ((l.drop 6).toString.splitOn ",").filter (· ≠ "") |>.map String.toNat!
  | none => []

/-- `STEP <target> …`: the encoder's steps of each of the `n` selected functions. -/
def traceSteps (trace : List String) (target : String) (n : Nat) : alloc.vec.Vec (alloc.vec.Vec Step) :=
  let rows := trace.filterMap fun l => match l.splitOn " " with
    | ["STEP", t, i, first, count, kind, out, phase, aux, off] =>
      if t == target then
        some (i.toNat!, (BeamcCore.Verify.encode.verify.Step.mk ⟨BitVec.ofNat _ first.toNat!⟩
          ⟨BitVec.ofNat _ count.toNat!⟩ ⟨BitVec.ofNat _ kind.toNat!⟩ ⟨BitVec.ofNat _ out.toNat!⟩
          ⟨BitVec.ofNat _ phase.toNat!⟩ ⟨BitVec.ofNat _ aux.toNat!⟩ ⟨BitVec.ofNat _ off.toNat!⟩ : Step))
      else none
    | _ => none
  vec ((List.range n).map fun i => vec (rows.filterMap fun (j, st) => if j == i then some st else none))

/-- The number of `STEP <target>` lines of the trace (none may be dropped). -/
def traceStepRows (trace : List String) (target : String) : Nat :=
  (trace.filter fun l => l.startsWith s!"STEP {target} ").length

/-- The number of steps kept. -/
def stepsRows (steps : alloc.vec.Vec (alloc.vec.Vec Step)) : Nat :=
  steps.val.foldl (fun n s => n + s.val.length) 0

/-- `FUNCOFF <target> …`: each function's `text_offset`. -/
def traceFuncOffsets (trace : List String) (target : String) : List Nat :=
  match trace.find? (·.startsWith s!"FUNCOFF {target} ") with
  | some l => ((l.drop (9 + target.length)).toString.splitOn ",").filter (· ≠ "") |>.map String.toNat!
  | none => []

/-- `XRET <target> <offset> <size>`: the certified build's `beamc_xret` symbol, if exactly one line
gives it. -/
def traceXret (trace : List String) (target : String) : Option (Nat × Nat) :=
  match trace.filterMap (fun l => match l.splitOn " " with
      | ["XRET", t, off, size] => if t == target then some (off.toNat!, size.toNat!) else none
      | _ => none) with
  | [x] => some x
  | _ => none

/-- A relocation as Rust's `Debug` prints it (the trace's `RELOC` lines). -/
def relocDebug (r : BeamcCore.Verify.encode.Relocation) : String :=
  let kind : BeamcCore.Verify.encode.RelocKind → String
    | .X86PcRel32 => "X86PcRel32" | .X86Pc32 => "X86Pc32" | .AArch64Call26 => "AArch64Call26"
    | .AArch64AdrpPage21 => "AArch64AdrpPage21" | .AArch64AddLo12 => "AArch64AddLo12"
    | .Abs64 => "Abs64"
  s!"Relocation \{ offset: {r.offset.val}, symbol: \"{r.symbol}\", kind: {kind r.kind}, addend: {r.addend.val} }"

/-- A stack-map row as Rust's `Debug` prints it (the trace's `STACKMAP` lines). -/
def stackMapDebug (e : beamc_core.abi.StackMapEntry) : String :=
  let loc : beamc_core.abi.GcLocKind → String
    | .PhysReg => "PhysReg" | .StackSlot => "StackSlot" | .SavedCsrMask => "SavedCsrMask"
  let kind : beamc_core.abi.GcRootKind → String
    | .TaggedTerm => "TaggedTerm" | .RawHeapPtr => "RawHeapPtr" | .BinaryMatchBase => "BinaryMatchBase"
  let root (r : beamc_core.abi.StackMapRoot) : String :=
    s!"StackMapRoot \{ loc_kind: {loc r.loc_kind}, root_kind: {kind r.root_kind}, reg_or_slot: {r.reg_or_slot.val} }"
  s!"StackMapEntry \{ pc_offset: {e.pc_offset.val}, frame_size: {e.frame_size.val}, roots: [{", ".intercalate (e.roots.val.map root)}] }"

/-- The steps of each function cover its Mach ops exactly, in order. -/
def stepsCover (mach : BeamcCore.Mach.mach.PhysMachProgram) (steps : alloc.vec.Vec (alloc.vec.Vec Step)) :
    Bool :=
  mach.functions.val.length == steps.val.length &&
  (mach.functions.val.zip steps.val).all fun (f, ss) =>
    let (next, ok) := ss.val.foldl (fun (k, ok) st => (k + st.count.val, ok && st.first.val == k)) (0, true)
    ok && next == f.ops.val.length

end BeamcProofs.DiffFuzz.F0Stages
