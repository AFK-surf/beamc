/-
Every extracted stage of the compiler, run on the bytes of real modules, for `scripts/stage-diff.py` to
compare with the Rust stages (`beamc-fuzz-helper stage-trace`; `U-AENEAS-BREADTH`).

usage: StageRunner [--broken] <cases.jsonl> <out.jsonl>

Each stage reads the value the stage before it gave in Lean, never the Rust one. What is not extracted
comes from the Rust run (the case's `in`): the oracle's witness, the cut certificates, `extra_external`, the
encoder's image and witness, the object the driver writes. The routes, the stages' names and the order are `stage_trace.rs`'s.

The encoding validator calls encoder functions Lean only declares: `clone_with` gives it
`DiffFuzz/RunEncoder.lean`'s in their place, and a program that needs another of them panics.
`--broken` runs the control of the comparison: selection with one extracted function changed, a copy of
`mach.peephole.cond_invertible` that answers `false`.
Executable only: nothing here is a proof.
-/
import BeamcProofs.DiffFuzz.F0Stages
import BeamcProofs.DiffFuzz.FromJson
import BeamcProofs.DiffFuzz.RunEncoder

open Lean Elab Command Aeneas Aeneas.Std Aeneas.Std.Result
open BeamcProofs.DiffFuzz.LeanSource BeamcProofs.DiffFuzz.F0Stages

derive_missing Lean.FromJson BeamcCore.Opt.witness.ProgramWitness
derive_missing Lean.FromJson BeamcCore.Mach.mach.PhysMachProgram
derive_missing Lean.FromJson BeamcCore.Opt.ssa.SsaProgram
derive_missing Lean.ToJson BeamcCore.MachVerify.mach_verify.linear.table.Elem
derive_missing Lean.ToJson BeamcCore.MachVerify.mach_verify.linear.table.Form
derive_missing Lean.FromJson BeamcCore.Lift.beam.BeamProgram
derive_missing Lean.FromJson BeamcCore.Mach.lower_rt.LowProgram

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
open BeamcProofs.DiffFuzz.RunEncoder in
clone_with BeamcCore.Verify.encode.verify.verify_encoded_layout_certified
  encode.native.cold_copies.Sites.with_tables Encoder.with_tables
  encode.native.cold_copies.Sites Encoder.Sites
  encode.native.cold_copies.Sites.sync Encoder.sync
  encode.native.cold_copies.Sites.emit_checked Encoder.emit_checked
  encode.sym_ref_name Encoder.sym_ref_name
  encode.native.stub_kind Encoder.stub_kind

namespace StageRunner

/-- The changed function of `--broken`. -/
def never (_ : beamc_core.mach.Cond) : Result Bool := ok false

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
clone_with BeamcCore.Mach.mach.select_and_validate_mode BeamcCore.Mach.mach.peephole.cond_invertible never

/-- The stages' answers, in order, and when the last one came. -/
abbrev Out := StateT (Array (String × Json) × Nat) IO

instance : ToJson Unit := ⟨fun _ => Json.null⟩

/-- Keeps an answer, and prints how long it took if that is over a second. -/
def emit (at_ : String) (j : Json) : Out Unit := do
  let now ← IO.monoMsNow
  let (answers, last) ← get
  if now - last > 1000 then
    IO.println s!"    {at_} {now - last} ms"
    (← IO.getStdout).flush
  set (answers.push (at_, j), now)

/-- A stage's answer: `{"Ok": value}`, `{"Err": message}` or `"Panic"`; its value, if any. -/
def stage {α E : Type} [ToJson α] (message : E → String) (at_ : String)
    (r : Result (core.result.Result α E)) : Out (Option α) := do
  match r.match with
  | .ok (.Ok a) => emit at_ (Json.mkObj [("Ok", toJson a)]); return some a
  | .ok (.Err e) => emit at_ (Json.mkObj [("Err", toJson (message e))]); return none
  | .vis _ _ => emit at_ "Panic"; return none
  | .div => emit at_ "Diverged"; return none

def total {α : Type} [ToJson α] (at_ : String) (r : Result α) : Out (Option α) :=
  stage (E := Unit) (fun _ => "") at_ (do let a ← r; ok (.Ok a))

structure Case where
  id : String
  modules : List (Slice Std.U8)
  inputs : Json

/-- An input of the case; an unreadable one is an answer no Rust run gives. -/
def input {α : Type} [FromJson α] (c : Case) (key : String) : Out (Option α) := do
  match c.inputs.getObjVal? key with
  | .error _ => return none
  | .ok .null => return none
  | .ok j => match fromJson? j with
    | .ok a => return some a
    | .error e => emit s!"IN.{key}" (toJson s!"unreadable: {e}"); return none

abbrev Image := BeamcCore.Verify.encode.CompiledProgram × BeamcCore.Verify.encode.EncodeWitness

/-- The literals of the object against a snapshot of the image. -/
def objectLiterals (image : BeamcCore.Verify.encode.CompiledProgram) (object : Slice Std.U8) :
    Result (core.result.Result Unit BeamcCore.Opt.CompileError) := do
  let snap ← BeamcCore.Verify.encode.verify.objlits.snapshot image
  match snap with
  | .Ok snap => BeamcCore.Verify.encode.verify.objlits.verify_object_literals snap object
  | .Err e => ok (.Err e)

/-- `stage_trace.rs`'s `back`. -/
def back (broken : Bool) (c : Case) (route : String) (cert : Bool) (low : BeamcCore.Mach.lower_rt.LowProgram) : Out Unit := do
  let some extra ← input (α := alloc.vec.Vec BeamcCore.Opt.ssa.FuncId) c s!"{route}.extra" | return
  for (isa, target) in [("x86", BeamcCore.Opt.Target.LinuxX86_64), ("a64", .LinuxAArch64)] do
    let some regalloc ← input (α := alloc.vec.Vec BeamcCore.Opt.witness.FuncRegAllocWitness) c
      s!"{route}.{isa}.regalloc" | continue
    let some m ← stage (·.message) s!"{route}.{isa}.select"
      ((if broken then Ran.BeamcCore.Mach.mach.select_and_validate_mode
        else BeamcCore.Mach.mach.select_and_validate_mode) low target regalloc.deref extra.deref cert) | continue
    let mut ctx := vec []
    if cert then
      ctx := (← total s!"{route}.{isa}.match_ctx"
        (BeamcCore.Orch.mach.match_read.facts.compute_match_ctx_params_with_external low extra.deref)).getD (vec [])
      let _ ← stage (·.message) s!"{route}.{isa}.strict"
        (BeamcCore.MachVerify.mach_verify.linear.check_program_strict low target m ctx.deref)
      if let some certs ← input (α := alloc.vec.Vec BeamcCore.Opt.certfmt.Cert) c s!"{route}.{isa}.cut_certs" then
        let _ ← total s!"{route}.{isa}.cut"
          (BeamcCore.CertCheck.certcheck_mach.path_check.check_program_cut low target m certs.deref)
        for (what, m, certs) in (← input (α := List (String × BeamcCore.Mach.mach.PhysMachProgram × alloc.vec.Vec BeamcCore.Opt.certfmt.Cert)) c
            s!"{route}.{isa}.odd_certs").getD [] do
          let _ ← total s!"{route}.{isa}.cert_{what}"
            (BeamcCore.CertCheck.certcheck_mach.path_check.check_program_cut low target m certs.deref)
        for what in ["csr_base", "jump_table", "bif_cmp_raw", "heap_check", "stub_words", "exc_key"] do
          if let some changed ← input (α := BeamcCore.Mach.mach.PhysMachProgram) c s!"{route}.{isa}.odd_{what}" then
            let _ ← total s!"{route}.{isa}.cut_{what}"
              (BeamcCore.CertCheck.certcheck_mach.path_check.check_program_cut low target changed certs.deref)
    for what in ["float", "setcc", "register"] do
      if let some changed ← input (α := BeamcCore.Mach.mach.PhysMachProgram) c s!"{route}.{isa}.odd_{what}" then
        let _ ← stage (·.message) s!"{route}.{isa}.odd_{what}"
          (BeamcCore.MachVerify.mach_verify.linear.check_program_strict low target changed ctx.deref)
    if isa == "a64" then
      if let some (p, object) ← input (α := BeamcCore.Verify.encode.CompiledProgram × alloc.vec.Vec Std.U8) c s!"{route}.macho.glued" then
        let _ ← stage (·.message) s!"{route}.macho.tables"
          (BeamcCore.Verify.encode.verify.objtab.verify_object_tables p object.deref)
        let _ ← stage (·.message) s!"{route}.macho.literals" (objectLiterals p object.deref)
    -- The validator without the certified build's restriction to its own kinds of step.
    if let some (image, _) ← input (α := Image) c s!"{route}.{isa}.plain" then
      for what in ["sites", "table", "outlined", "jcc"] do
        if let some w ← input (α := BeamcCore.Verify.encode.EncodeWitness) c s!"{route}.{isa}.refused_{what}" then
          let _ ← stage (·.message) s!"{route}.{isa}.refused_{what}" (Ran.BeamcCore.Verify.encode.verify.verify_encoded_layout_certified m image w)
      for seed in (← input (α := List Nat) c s!"{route}.{isa}.plain_seeds").getD [] do
        if let some w ← input (α := BeamcCore.Verify.encode.EncodeWitness) c s!"{route}.{isa}.plain_witness.{seed}" then
          let _ ← stage (·.message) s!"{route}.{isa}.plain_verify.{seed}" (Ran.BeamcCore.Verify.encode.verify.verify_encoded_layout m image w)
    let some (image, w) ← input (α := Image) c s!"{route}.{isa}.encoded" | continue
    if let some (p, object) ← input (α := BeamcCore.Verify.encode.CompiledProgram × alloc.vec.Vec Std.U8) c s!"{route}.{isa}.glued" then
      let _ ← stage (·.message) s!"{route}.{isa}.glued_tables"
        (BeamcCore.Verify.encode.verify.objtab.verify_object_tables p object.deref)
      let _ ← stage (·.message) s!"{route}.{isa}.glued_literals" (objectLiterals image object.deref)
      if let some object ← input (α := alloc.vec.Vec Std.U8) c s!"{route}.{isa}.packed" then
        let _ ← stage (·.message) s!"{route}.{isa}.packed_tables"
          (BeamcCore.Verify.encode.verify.objtab.verify_object_tables p object.deref)
    if let some object ← input (α := alloc.vec.Vec Std.U8) c s!"{route}.{isa}.object" then
      for (what, check) in [("tables", BeamcCore.Verify.encode.verify.objtab.verify_object_tables), ("literals", objectLiterals)] do
        let _ ← stage (·.message) s!"{route}.{isa}.{what}" (check image object.deref)
        if let some at_ ← input (α := Nat) c s!"{route}.{isa}.{what}_changed" then
          let changed := object.val.modify at_ (· ^^^ 1#u8)
          let _ ← stage (·.message) s!"{route}.{isa}.{what}_changed" (check image (slice changed))
    -- What the checks answer on changed programs and images (`mutants.rs`).
    for seed in (← input (α := List Nat) c s!"{route}.{isa}.seeds").getD [] do
      let at_ (what : String) := s!"{route}.{isa}.mutant_{what}.{seed}"
      if let some changed ← input (α := BeamcCore.Mach.mach.PhysMachProgram) c s!"{route}.{isa}.mutant.{seed}" then
        let _ ← stage (·.message) (at_ "strict")
          (BeamcCore.MachVerify.mach_verify.linear.check_program_strict low target changed ctx.deref)
        if let some (image, w) ← input (α := Image) c (at_ "encoded") then
          let _ ← stage (·.message) (at_ "verify")
            (Ran.BeamcCore.Verify.encode.verify.verify_encoded_layout_certified changed image w)
      if let some (image, w) ← input (α := Image) c (at_ "image") then
        let _ ← stage (·.message) (at_ "image_verify")
          (Ran.BeamcCore.Verify.encode.verify.verify_encoded_layout_certified m image w)
    -- The validator re-emits with encoder functions Lean only declares: in the default build some steps, for
    -- AArch64 the start of every function.
    unless cert && target matches .LinuxX86_64 do continue
    let _ ← stage (·.message) s!"{route}.{isa}.verify"
      (Ran.BeamcCore.Verify.encode.verify.verify_encoded_layout_certified m image w)

/-- Selection and the strict check of a changed lowered program, `stage_trace.rs`'s `ssa_back`. -/
def madeBack (c : Case) (at_ : String) (low : BeamcCore.Mach.lower_rt.LowProgram) : Out Unit := do
  for (isa, target) in [("x86", BeamcCore.Opt.Target.LinuxX86_64), ("a64", .LinuxAArch64)] do
    let none_ : Slice BeamcCore.Opt.ssa.FuncId := slice []
    let some m ← stage (·.message) s!"{at_}.{isa}.select"
      (BeamcCore.Mach.mach.select_and_validate_mode low target (slice []) none_ true) | continue
    let ctx := (← total s!"{at_}.{isa}.match_ctx"
      (BeamcCore.Orch.mach.match_read.facts.compute_match_ctx_params_with_external low none_)).getD (vec [])
    let _ ← stage (·.message) s!"{at_}.{isa}.strict"
      (BeamcCore.MachVerify.mach_verify.linear.check_program_strict low target m ctx.deref)
    if isa == "x86" then
      if let some (image, w) ← input (α := Image) c s!"{at_}.encoded" then
        let _ ← stage (·.message) s!"{at_}.verify"
          (Ran.BeamcCore.Verify.encode.verify.verify_encoded_layout_certified m image w)

/-- What the certified build's stages answer on changed decoded, lifted and lowered programs, `stage_trace.rs`'s `ssa_mutants`. -/
def made (c : Case) (prog : BeamcCore.Lift.beam.BeamProgram) (core : BeamcCore.Opt.ssa.SsaProgram) : Out Unit := do
  let certified := BeamcProofs.Top.certifiedMode
  for (what, changed) in (← input (α := List (String × BeamcCore.Lift.beam.BeamProgram)) c "cert.odd_selects").getD [] do
    let _ ← stage (·.message) s!"cert.odd_select.{what}" (BeamcCore.Lift.ssa.program.check_narrow changed core true)
  for seed in (← input (α := List Nat) c "cert.ssa_seeds").getD [] do
    let at_ (what : String) := s!"cert.ssa_{what}.{seed}"
    if let some changed ← input (α := BeamcCore.Lift.beam.BeamProgram) c (at_ "beam") then
      let _ ← stage (·.message) (at_ "narrow") (BeamcCore.Lift.ssa.program.check_narrow changed core true)
      let _ ← stage (·.message) (at_ "lift") (BeamcCore.Lift.ssa.program.lift_program_mode changed certified)
    if let some changed ← input (α := BeamcCore.Opt.ssa.SsaProgram) c (at_ "core") then
      let _ ← stage (·.message) (at_ "verify") (changed.functions.val.foldlM (init := .Ok ()) fun
        | .Ok _, f => BeamcCore.Lift.ssa.verify.verify_function f
        | .Err e, _ => ok (.Err e))
      let _ ← stage (·.message) (at_ "wf") (BeamcCore.Opt.opt.wf.check_program changed)
      let _ ← stage (·.message) (at_ "narrow") (BeamcCore.Lift.ssa.program.check_narrow prog changed true)
      if seed % 4 == 2 then
        let _ ← stage (·.message) (at_ "prod_lower") (BeamcCore.LowerRt.lower_rt.lower_program_mode changed .LinuxX86_64 0#u64)
      if let some low ← stage (·.message) (at_ "lower")
          (BeamcCore.LowerRt.lower_rt.lower_program_mode changed .LinuxX86_64 certified) then
        madeBack c (at_ "made") low
        if let some low ← input (α := BeamcCore.Mach.lower_rt.LowProgram) c (at_ "low") then
          madeBack c (at_ "changed") low

def lookup (asked : String × String × Std.Usize) : Result (Option Std.U16) := do
  let m ← alloc.string.String.Insts.CoreOpsDerefDerefStr.deref asked.1
  let f ← alloc.string.String.Insts.CoreOpsDerefDerefStr.deref asked.2.1
  BeamcCore.Mach.abi_names.direct_bif.lookup m f asked.2.2

/-- The functions of Rust's library that Lean has by hand, `stage_trace.rs`'s `library`. -/
def libraryInts (p : Std.U64 × Std.U64) :
    Result (Std.U64 × Std.U32 × Std.U32 × (Std.I16 × Std.I32 × Std.I32 × Std.I64) × Std.Usize) := do
  let (x, y) := p
  let small : Std.U8 := UScalar.cast .U8 x
  let multiple ← if 1 ≤ y.val ∧ y.val ≤ 8 ∧ x.val < 2 ^ 62 then
      core.num.Usize.next_multiple_of (UScalar.cast .Usize x) (UScalar.cast .Usize y)
    else ok 0#usize
  let a ← core.num.U64.wrapping_neg x
  let b ← core.num.U32.saturating_mul (UScalar.cast .U32 x) (UScalar.cast .U32 y)
  let c ← core.num.U8.count_ones small
  let d ← I16.Insts.CoreConvertFromU8.from small
  let e ← I32.Insts.CoreConvertFromU8.from small
  let f ← I32.Insts.CoreConvertFromU16.from (UScalar.cast .U16 x)
  let g ← I64.Insts.CoreConvertFromU32.from (UScalar.cast .U32 x)
  ok (a, b, c, (d, e, f, g), multiple)

def text : core.result.Result String alloc.string.FromUtf8Error → Option String
  | .Ok s => some s
  | .Err _ => none

def libraryTexts (p : String × alloc.vec.Vec Std.U8) :
    Result (Option String × String × Bool × Bool × Bool × List Std.U8 × String) := do
  let (t, b) := p
  let read ← alloc.string.String.from_utf8 b
  let again ← BeamcCore.Verify.alloc.string.String.from_utf8 b
  let u := (text read).getD ""
  let view ← alloc.string.String.Insts.CoreOpsDerefDerefStr.deref u
  let own ← alloc.string.String.as_str t
  let joined ← alloc.string.String.with_capacity 0#usize
  let joined ← alloc.string.String.push_str joined own
  let last ← Char.Insts.CoreConvertFromU8.from (b.val.getLast?.getD 233#u8)
  let joined ← alloc.string.String.push joined last
  let joined ← alloc.string.String.push_str joined view
  let same ← _root_.alloc.string.String.Insts.CoreCmpPartialEqString.eq t u
  let same₁ ← Str.Insts.CoreCmpPartialEqStr.eq own view
  let same₂ ← alloc.string.String.Insts.CoreCmpPartialEqStr.eq t view
  let same₃ ← alloc.string.String.Insts.CoreCmpPartialEqShared0Str.eq t view
  let same₄ ← BeamcCore.Opt.alloc.string.String.Insts.CoreCmpPartialEqShared0Str.eq t view
  let differ ← alloc.string.String.Insts.CoreCmpPartialEqShared0Str.ne t view
  let bytes ← alloc.string.String.as_bytes t
  let copy ← alloc.string.String.Insts.CoreConvertFromShared0Str.from view
  if text again != text read || same != same₂ || same != same₃ || same != same₄ then .fail .panic else
  ok (text read, joined, same, same₁, differ, bytes.val, copy)

def libraryPairs (x y : Bool × Std.U32 × Option Std.U32) : Result (Nat × Bool × Bool × Bool × Bool × Bool) := do
  let u32 := core.cmp.PartialEqU32
  let bool := core.cmp.PartialEqBool
  let option := BeamcCore.LowerRt.core.option.Option.Insts.CoreCmpPartialEqOption u32
  let order ← Bool.Insts.CoreCmpOrd.cmp x.1 y.1
  let order := match order with
    | .lt => 0
    | .eq => 1
    | .gt => 2
  let pair ← Pair.Insts.CoreCmpPartialEqPair.eq u32 bool (x.2.1, x.1) (y.2.1, y.1)
  let pair' ← Pair.Insts.CoreCmpPartialEqPair.ne u32 bool (x.2.1, x.1) (y.2.1, y.1)
  let triple ← TupleVUT.Insts.CoreCmpPartialEqTupleVUT.eq bool u32 option x y
  let triple' ← TupleVUT.Insts.CoreCmpPartialEqTupleVUT.ne bool u32 option x y
  let opt ← BeamcCore.LowerRt.core.option.Option.Insts.CoreCmpPartialEqOption.eq u32 x.2.2 y.2.2
  ok (order, pair, pair', triple, triple', opt)

def stages (broken : Bool) (c : Case) : Out Unit := do
  if let some asked ← input (α := List (String × String × Std.Usize)) c "bif_table" then
    let _ ← total "bif_table" (asked.mapM lookup)
    let streams := (← input (α := List (alloc.vec.Vec Std.U8 × Std.Usize)) c "streams").getD []
    let some ints ← input (α := List (Std.U64 × Std.U64)) c "library_ints" | return
    let _ ← total "library_ints" (ints.mapM libraryInts)
    let some texts ← input (α := List (String × alloc.vec.Vec Std.U8)) c "library_texts" | return
    let _ ← total "library_texts" (texts.mapM libraryTexts)
    let some keys ← input (α := List (List Std.U64)) c "library_sort" | return
    let _ ← total "sort" (keys.mapM fun v => do
      let v ← BeamcCore.Orch.opt.util.sort_u64 (slice v)
      ok v.val)
    let _ ← total "strict_table" (do
      let rows ← BeamcCore.MachVerify.mach_verify.linear.table.TABLE
      ok (rows.val.map fun t => (t.form, t.elems.val)))
    let values := [(false, 0#u32, none), (false, 1#u32, none), (true, 0#u32, some 0#u32), (true, 0#u32, some 1#u32), (false, 0#u32, some 0#u32)]
    let _ ← total "library_pairs" ((values.flatMap fun x => values.map (libraryPairs x)).mapM id)
    let _ ← total "inflate" (streams.mapM fun (z, most) => BeamcCore.Verify.encode.verify.inflate.inflate_zlib z.deref most)
    return
  if let some (image, p, object) ← input
      (α := BeamcCore.Verify.encode.CompiledProgram × BeamcCore.Verify.encode.CompiledProgram × alloc.vec.Vec Std.U8) c "object" then
    let _ ← stage (·.message) "object_tables" (BeamcCore.Verify.encode.verify.objtab.verify_object_tables p object.deref)
    if let some object ← input (α := alloc.vec.Vec Std.U8) c "object_deflated" then
      let _ ← stage (·.message) "object_tables_deflated" (BeamcCore.Verify.encode.verify.objtab.verify_object_tables p object.deref)
    let _ ← stage (·.message) "object_literals" (objectLiterals image object.deref)
    return
  let mut modules := []
  for (raw, i) in c.modules.zipIdx do
    let some m ← stage (·.message) s!"decode.{i}" (beamc_core.beam.decode_module raw) | return
    let some (_, m) ← total s!"strip.{i}" (BeamcCore.Reflect.beam.take_reflection_chunks m) | return
    modules := modules ++ [m]
  let _ ← stage (·.message) "fragment" (beamc_core.beam.check_fragment (slice modules) true)
  let prog : BeamcCore.Lift.beam.BeamProgram := { modules := vec modules }
  let certified := BeamcProofs.Top.certifiedMode
  if let some core ← stage (·.message) "cert.lift" (BeamcCore.Lift.ssa.program.lift_program_mode prog certified) then
    let _ ← stage (·.message) "cert.narrow" (BeamcCore.Lift.ssa.program.check_narrow prog core true)
    let _ ← stage (·.message) "cert.wf" (BeamcCore.Opt.opt.wf.check_program core)
    made c prog core
    if let some low ← stage (·.message) "cert.lower"
        (BeamcCore.LowerRt.lower_rt.lower_program_mode core .LinuxX86_64 certified) then
      back broken c "cert" true low
  if let some core ← stage (·.message) "prod.lift" (BeamcCore.Lift.ssa.program.lift_program_mode prog 0#u64) then
    let some w ← input (α := BeamcCore.Opt.witness.ProgramWitness) c "prod.witness" | return
    if let some optimized ← stage (·.message) "prod.optimize" (BeamcCore.Opt.opt.optimize_program core w) then
      if let some low ← stage (·.message) "prod.lower"
          (BeamcCore.LowerRt.lower_rt.lower_program_mode optimized .LinuxX86_64 0#u64) then
        back broken c "prod" false low

def parseCase (j : Json) : Except String Case := do
  let modules ← (← (← j.getObjVal? "modules").getArr?).toList.mapM fun m => do
    let v : alloc.vec.Vec Std.U8 ← fromJson? m
    return slice v.val
  return { id := ← (← j.getObjVal? "id").getStr?, modules, inputs := ← j.getObjVal? "in" }

/-- `cases.jsonl` holds one case a line; the answers of each are one line of `out.jsonl`. -/
def main (args : List String) : IO UInt32 := do
  let broken := args.head? == some "--broken"
  let [cases, out] := args.drop (if broken then 1 else 0) | IO.eprintln "usage: StageRunner [--broken] <cases.jsonl> <out.jsonl>"; return 2
  let h ← IO.FS.Handle.mk out .write
  let input ← IO.FS.Handle.mk cases .read
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    match Json.parse line >>= parseCase with
    | .error e => IO.eprintln s!"unreadable case: {e}"; return 2
    | .ok c =>
      let t0 ← IO.monoMsNow
      let (_, answers, _) ← (stages broken c).run (#[], t0)
      h.putStrLn (Json.mkObj [("id", toJson c.id), ("stages", Json.mkObj answers.toList)]).compress
      h.flush
      IO.println s!"{c.id} {(← IO.monoMsNow) - t0} ms"
      (← IO.getStdout).flush
  return 0

end StageRunner

def main := StageRunner.main
