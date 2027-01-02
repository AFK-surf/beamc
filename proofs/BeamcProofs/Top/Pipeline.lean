/-
The compiler, the source program and the native execution, as the top-level theorem
(`BeamcProofs/Top.lean`) talks about them.

* `CompileSpec` is the extracted orchestration `compile_program_with` (`crates/beamc-core/src/lib.rs`,
  the `orch` slice; `Top/Orch.lean` proves a run is a `CompileSpec`) written as the composition
  of the extracted stages it calls, up to instruction selection. What is not extracted: reading
  the raw modules by index (`SliceModules`, `META-EXTRACT-ORCH`) and the production ends
  (`ModuleReflection::from_parts`, `reflected_fun_ids_for_low`, `encode_program` and
  `module_reflection::attach`, `META-EXTRACT-ENCODE`); the obligations name what is missing
  (`Top/Obligations.lean`).
* `SourceProgramOf` is the BEAM program the theorem is about: every decoded module projected
  by the reference front end (`LiftSourceNames.projectModules`, `FullBeam` semantics).
* `NativeModel` is the trusted part: the event ABI of the runtime, the loader and the scheduler.
* `NativeRefines` is the conclusion: every execution of the final bytes is a prefix of a source
  execution, every native exit or return is one the source reaches, the machine never gets
  stuck, and an infinite native execution is matched by an infinite or blocking source run.
-/
import BeamcProofs.Sim.EndToEnd.CompilerStatic
import BeamcProofs.Sim.SsaToMach.StackMapCheck.Lowering
import BeamcProofs.Sim.SsaToMach.MachLowerStackMap
import BeamcProofs.Sim.MachToIsa.X86EmitOp
import BeamcProofs.Sim.MachToIsa.A64EmitOp
import BeamcProofs.Sim.MachToIsa.ExternRelocAgree
import BeamcProofs.Frontend.DecodeLiterals
import BeamcProofs.Frontend.StripReflection
import BeamcProofs.Spec.RuntimeAtoms
import BeamcProofs.Sim.BeamToSsa.LiftExportShadowed
import BeamcCore.Orch.Funs

namespace BeamcProofs.Top

variable {dataAddr : String → Option (BitVec 64)}

open Aeneas Aeneas.Std Result
open BeamcCore.Opt BeamcCore.Mach BeamcCore.LowerRt
open BeamcProofs.Spec FullMachine
open BeamcProofs.Sim
open BeamcProofs.Sim.BeamToSsa
open BeamcProofs.Opt.FullPassSound (eraseInternalEvents ExportedCall InfiniteRun VisiblePrefix)

/-! ## The compiler -/

/-- What `compile_program` does to a decoded module before lifting: the extracted
`beam::take_reflection_chunks` (`crates/beamc-core/src/beam/mod.rs`) moves the `Attr` and `CInf`
chunks out for module reflection, which afterwards only reads the module
(`ModuleReflection::from_parts(&module, ..)`). The rest of the module is unchanged
(`take_reflection_chunks_strip`). -/
def stripReflection (m : beamc_core.beam.BeamModule) : beamc_core.beam.BeamModule :=
  { m with attr_chunk := alloc.vec.Vec.new Std.U8, cinf_chunk := alloc.vec.Vec.new Std.U8 }

/-- `META-REFLECT`, discharged: the extracted chunk removal leaves exactly `stripReflection`. -/
theorem take_reflection_chunks_strip (m : beamc_core.beam.BeamModule) :
    ∃ chunks, BeamcCore.Reflect.beam.take_reflection_chunks m = ok (chunks, stripReflection m) :=
  ⟨_, BeamcProofs.Frontend.take_reflection_chunks_eq m⟩

/-- The intermediate programs of one `compile_program` run. -/
structure Stages where
  modules : List beamc_core.beam.BeamModule
  beam : BeamcCore.Lift.beam.BeamProgram
  core : ssa.SsaProgram
  optimized : ssa.SsaProgram
  low : lower_rt.LowProgram
  mach : mach.PhysMachProgram

/-- The certified build mode, `build_mode::CERTIFIED_BUILD` (`CERTIFIED | OPT_VERIFY`,
`crates/beamc-core/src/build_mode.rs`) as extracted (the Lift slice's constant, equal to the `orch` slice's, `certifiedMode_orch`): the mode
`compile_program_certified` passes, the one value of `compile_program_with`'s `mode` the top
theorems speak about (Top.lean, "The certified build"). -/
abbrev certifiedMode : Std.U64 := BeamcCore.Lift.build_mode.CERTIFIED_BUILD

/-- `mode & build_mode::CERTIFIED != 0`, the test `compile_program_with` makes, as extracted. -/
def certified (mode : Std.U64) : Bool := (mode &&& BeamcCore.Orch.build_mode.CERTIFIED) != 0#u64

/-- The optimizer step of `compile_program_with` in build mode `mode`: in the certified build the
optimizer does not run (only its read-only IR contract check `wf::check_program` does) and the
optimized program is the lifted one. -/
def OptimizeStep (mode : Std.U64) (w : witness.ProgramWitness) (p q : ssa.SsaProgram) : Prop :=
  if certified mode then BeamcCore.Orch.opt.wf.check_program p = ok (.Ok ()) ∧ q = p
  else opt.optimize_program p w = ok (.Ok q)

/-- `certifiedMode` is the Lift slice's `build_mode::CERTIFIED_BUILD` (the constant the lifter's
`export_shadowed_mode` compares with); it is the Orch slice's too, the value `compile_program_certified`
passes. -/
theorem certifiedMode_lift : certifiedMode = BeamcCore.Lift.build_mode.CERTIFIED_BUILD := rfl

theorem certifiedMode_orch : certifiedMode = BeamcCore.Orch.build_mode.CERTIFIED_BUILD := by
  unfold certifiedMode BeamcCore.Orch.build_mode.CERTIFIED_BUILD BeamcCore.Orch.build_mode.CERTIFIED
    BeamcCore.Orch.build_mode.OPT_VERIFY BeamcCore.Lift.build_mode.CERTIFIED_BUILD
    BeamcCore.Lift.build_mode.CERTIFIED BeamcCore.Lift.build_mode.OPT_VERIFY
  rfl

/-- `mode & build_mode::CUT_SWITCH != 0`, the test `compile_program_with` makes in a certified build
to choose Route B's acceptance check (`certcheck_mach::check_program_cut`) instead of the strict
linear checker (CUT-SWITCH, a feature switch until the top theorems move to it). -/
def cutSwitch (mode : Std.U64) : Bool := (mode &&& BeamcCore.Orch.build_mode.CUT_SWITCH) != 0#u64

/-- The certified build mode the top theorems speak about has CUT-SWITCH off: its selection is
accepted by the strict linear checker. -/
theorem cutSwitch_certifiedMode : cutSwitch certifiedMode = false := by
  unfold cutSwitch certifiedMode BeamcCore.Lift.build_mode.CERTIFIED_BUILD
    BeamcCore.Lift.build_mode.CERTIFIED BeamcCore.Lift.build_mode.OPT_VERIFY
    BeamcCore.Orch.build_mode.CUT_SWITCH
  first | decide | rfl

theorem certified_certifiedMode : certified certifiedMode = true := by
  unfold certified certifiedMode BeamcCore.Lift.build_mode.CERTIFIED_BUILD
    BeamcCore.Lift.build_mode.CERTIFIED BeamcCore.Lift.build_mode.OPT_VERIFY
    BeamcCore.Orch.build_mode.CERTIFIED
  first | decide | rfl

/-- The certified build mode passes `lower_rt`'s certified test (`mode & build_mode::CERTIFIED != 0`
in `lower_program_mode`). -/
theorem certifiedMode_lowerRt :
    certifiedMode &&& BeamcCore.LowerRt.build_mode.CERTIFIED ≠ 0#u64 := by
  unfold certifiedMode BeamcCore.Lift.build_mode.CERTIFIED_BUILD BeamcCore.Lift.build_mode.CERTIFIED
    BeamcCore.Lift.build_mode.OPT_VERIFY BeamcCore.LowerRt.build_mode.CERTIFIED
  decide

/-- The certified build mode passes the lifter's certified test (`mode & build_mode::CERTIFIED_BUILD
== CERTIFIED_BUILD` in `export_shadowed_mode`). -/
theorem certifiedMode_lifts :
    certifiedMode &&& BeamcCore.Lift.build_mode.CERTIFIED_BUILD =
      BeamcCore.Lift.build_mode.CERTIFIED_BUILD := by
  unfold certifiedMode BeamcCore.Lift.build_mode.CERTIFIED_BUILD BeamcCore.Lift.build_mode.CERTIFIED
    BeamcCore.Lift.build_mode.OPT_VERIFY
  decide

/-- **A certified build mode**: the three tests a run's stages make of the mode outside the selection
check (`compile_program_with`'s `mode & CERTIFIED`, `lower_program_mode`'s `mode & CERTIFIED`, the
lifter's `mode & CERTIFIED_BUILD == CERTIFIED_BUILD`).
`certifiedMode` (strict selection check) and the CUT mode (`cutMode`, `Top/General.lean`, Route B's check) are
both; every front-end fact of a run reads the mode only through these, and the selection facts it
reads are given at either check (`ImageFuns.sel_header`). -/
class CertMode (mode : Std.U64) : Prop where
  certified : certified mode = true
  lowerRt : mode &&& BeamcCore.LowerRt.build_mode.CERTIFIED ≠ 0#u64
  lifts : mode &&& BeamcCore.Lift.build_mode.CERTIFIED_BUILD =
    BeamcCore.Lift.build_mode.CERTIFIED_BUILD

instance : CertMode certifiedMode :=
  ⟨certified_certifiedMode, certifiedMode_lowerRt, certifiedMode_lifts⟩

/-- `compile_program_with` in build mode `mode` reached `finish` with these stages: every
stage is the extracted function the Rust orchestration calls, applied to the previous stage's
`Ok` result (`compile_program_with`, `crates/beamc-core/src/lib.rs`).

`extra` is the `extra_external` list computed by `reflected_fun_ids_for_low` (not extracted).
The top-level theorem holds for every `extra`, so that function needs no model. -/
structure CompileSpec (mode : Std.U64) (raw : List (Slice Std.U8)) (target : Target)
    (witness : witness.ProgramWitness) (extra : Slice ssa.FuncId) (st : Stages) : Prop where
  decoded : List.Forall₂ (fun r m => ∃ decoded, beamc_core.beam.decode_module r = ok (.Ok decoded) ∧
    m = stripReflection decoded) raw st.modules
  program : st.beam.modules.val = st.modules
  lifted : BeamcCore.Lift.ssa.program.lift_program_mode st.beam mode = ok (.Ok st.core)
  optimized : OptimizeStep mode witness st.core st.optimized
  lowered : lower_rt.lower_program_mode st.optimized target mode = ok (.Ok st.low)
  /-- A certified build checked the lowered program again (`recheck_lowered`: `wf::check_function`
  and `verify_code` on every lowered function). -/
  rechecked : certified mode = true → BeamcCore.Orch.recheck_lowered st.low = ok (.Ok ())
  /-- Selection in the build mode: the certified build selects no jump tables
  (`select_and_validate_mode`). -/
  selected : mach.select_and_validate_mode st.low target witness.regalloc.deref extra (certified mode) =
    ok (.Ok st.mach)
  /-- A certified build accepted the selected program with the strict linear checker
  (`mach_verify::linear::check_program_strict` over the final Mach, with the match contexts the
  selector used, `compute_match_ctx_params_with_external`). The `orch` slice's constant is the
  `mach_verify` slice's extracted definition (`Orch/FunsExternal.lean`); the Bridge reads this field
  (`Sim/F0/CertBridgeSpec.lean`, `compileSpec_fits`). It joins a certified build's success to the
  selection obligations. -/
  strictChecked : certified mode = true → cutSwitch mode = false → ∃ mc,
    BeamcCore.Orch.mach.match_read.facts.compute_match_ctx_params_with_external st.low extra =
      ok mc ∧
    BeamcCore.Orch.mach_verify.linear.check_program_strict st.low target st.mach
      (alloc.vec.Vec.deref mc) = ok (.Ok ())
  /-- CUT-SWITCH: a certified build with the switch on accepted the selected program by Route B
  (`certcheck_mach::check_program_cut`: for every function, the segments E2 makes **in process**
  from the selected code (`mach_verify::segprod::produce`, never from the witness: the E2-ROOM
  wiring gate) and `check_mach` on the witness's untrusted certificate, `VALID`). The theorem
  quantifies over the witness, as for regalloc. -/
  cutChecked : certified mode = true → cutSwitch mode = true → ∃ fi code,
    BeamcCore.Orch.certcheck_mach.path_check.check_program_cut st.low target st.mach
      (alloc.vec.Vec.deref witness.cut_certs) = ok (fi, code) ∧
      (code != BeamcCore.Orch.opt_verify.VALID) = false
  /-- The selected program's atom table is the lifted program's, name by name (the orchestration
  checks it, fail closed, before `finish_checked`). -/
  atoms : st.mach.atom_table.val = st.core.atom_table.val
  /-- The fragment check (`beam::check_fragment`, before lifting): in the certified build every
  module passed `validate::check_fragment` (`Frontend.FragmentCheck`); otherwise it checks
  nothing. -/
  fragment : beamc_core.beam.check_fragment (alloc.vec.Vec.deref st.beam.modules) (certified mode) =
    ok (.Ok ())
  /-- The narrow certified build's checks (`ssa::program::check_narrow`, after lifting): in the
  certified build every instruction is in the allowlist and the lifted program has no `apply` that
  returns to its caller (`CallApply`) and no caught `send`; otherwise it checks nothing. -/
  narrow : BeamcCore.Lift.ssa.program.check_narrow st.beam st.core (certified mode) = ok (.Ok ())
  /-- The selected program's export rows are the lifted program's, row by row (the orchestration
  checks it, fail closed, before `finish_checked`; IMAGE-EXPORTS-AGREE). -/
  exports : st.mach.exports.val = st.core.exports.val

/-- **The lift of a certified run, at any certified mode, is the certified build's**: the form the
reference semantics' lemmas take (`LiftSourceNames.bifShadowed` reads `CERTIFIED_BUILD`'s shadow
set). -/
theorem CompileSpec.liftedCertified {bm : Std.U64} [CertMode bm] {raw : List (Slice Std.U8)}
    {target : Target} {witness : witness.ProgramWitness} {extra : Slice ssa.FuncId} {st : Stages}
    (compiled : CompileSpec bm raw target witness extra st) :
    BeamcCore.Lift.ssa.program.lift_program_mode st.beam BeamcCore.Lift.build_mode.CERTIFIED_BUILD =
      ok (.Ok st.core) :=
  (LiftExportShadowed.lift_program_mode_certified (CertMode.lifts (mode := bm)) st.beam).symm.trans
    compiled.lifted

/-- **`DECODE-LIT`**: the extracted ETF decoder accepts the `LitT` table of every module
`compile_program` lifts, since `decode_module` validated each of them with the same decoder
(`Frontend.decode_module_literalValues`). Consumed by `moduleLiterals`, whose fallback `[]` is
therefore never taken on a compiled program. -/
theorem CompileSpec.literals_decode {mode : Std.U64} {raw : List (Slice Std.U8)} {target : Target}
    {witness : witness.ProgramWitness} {extra : Slice ssa.FuncId} {st : Stages}
    (compiled : CompileSpec mode raw target witness extra st) (link : Frontend.Linkage) :
    ∀ m ∈ st.beam.modules.val, ∃ values, Frontend.literalValues link m.literals.val = ok values := by
  intro m member
  rw [compiled.program] at member
  have related : ∀ {rs : List (Slice Std.U8)} {ms : List beamc_core.beam.BeamModule},
      List.Forall₂ (fun r m => ∃ decoded, beamc_core.beam.decode_module r = ok (.Ok decoded) ∧
        m = stripReflection decoded) rs ms →
      ∀ m ∈ ms, ∃ decoded, (∃ r, beamc_core.beam.decode_module r = ok (.Ok decoded)) ∧
        m = stripReflection decoded := by
    intro rs ms h
    induction h with
    | nil => simp
    | cons head _ ih =>
      intro m inside
      rcases List.mem_cons.mp inside with rfl | later
      · obtain ⟨decoded, ok, rfl⟩ := head
        exact ⟨decoded, ⟨_, ok⟩, rfl⟩
      · exact ih m later
  obtain ⟨d, ⟨_, ok⟩, rfl⟩ := related compiled.decoded m member
  exact Frontend.decode_module_literalValues (m := d) link ok

/-- The SSA program `lower_rt` hands to instruction selection: the lowered function bodies
with the optimizer output's tables. -/
def loweredProgram (q : ssa.SsaProgram) (low : lower_rt.LowProgram) : ssa.SsaProgram :=
  { q with functions := alloc.vec.Vec.from (low.functions.val.map (·.ssa)) (by simp) }

/-- A compiled program as it is loaded. Addresses are offsets from the start of the code section:
the ISA semantics' pc (`x86LTSR` / `a64LTSR` index `text` from 0) and every address in `stackMap`,
`redsSites` and `entries` are such offsets (the model places the section at 0; the real load
address only shifts them, `TCB-LINK`). `text` is the code before linking (placeholder bytes at
relocation sites, `relocs`, which `x86LTSR` / `a64LTSR` never read; the reduction edge still does,
`ENC-REDS-RELOC`), `stackMap` the stack-map row the collector reads at a return-address
offset, `redsSites` the model's annotation of the reduction-check sites with their cost (chosen
with the proof, checked by `[G] redsSites`, not compared with the object). An `Image` read from a
written object or a Rust `CompiledProgram` (`Image.ofCompiled`) holds the bytes before linking;
that the linked bytes agree with them wherever a native run reads code is the `META-IMAGE`
obligation. -/
structure Image where
  text : List Std.U8
  stackMap : Nat → Option beamc_core.abi.StackMapEntry
  redsSites : Nat → Option Nat
  /-- The export table as loaded: the code address of the entry of exported function
  `module:function/arity` (atom indices of the image's atom table), the address the runtime jumps
  to when it starts a process there. The first data section `Image` carries (`IMAGE-DATA`). -/
  entries : Nat → Nat → Nat → Option Nat
  /-- The object's own relocation table (`CompiledProgram.relocs`, the written object's text
  relocations): the native semantics run `text` on `x86LTSR text relocs dataAddr` / `a64LTSR text relocs`,
  so a branch to an external symbol goes to that symbol (`externPc`) instead of running the
  linker's placeholder bytes, and any other relocated instruction is stuck (fail-closed). Read
  from the object, never chosen by a proof (`DriverAgrees` ties it to the compiled image). -/
  relocs : List BeamcProofs.Sim.Reloc
  /-- The object's atom table (`beamc_atom_table` in rodata, `CompiledProgram.atom_table`), the
  names the runtime registers when it loads the object (`IMAGE-DATA`). Read from the object, never
  chosen by a proof: the loader clause `model.link.names = obj.atoms` (`Top/General.lean`, `Stmt.endToEnd`) and
  `DriverAgrees` tie it to the compiler's atom table. -/
  atoms : List String
  /-- The object's function table, one row per compiled function in `CompiledProgram.funcs` order
  (the mach function index, `encode/mod.rs` `funcs.push`): `(xentry, mod_atom, arity)`, the
  x-entry offset in `text`, the function's module atom and its BEAM arity. What the runtime does at
  these x-entries (restart, apply) is `META-RT` (`THUNK-RETURN`, `ProgOfImage`); `DriverAgrees`
  ties the table to the compiled image (`IMAGE-DATA`). -/
  funcs : List (Nat × Nat × Nat) := []
  /-- The object's local fun signature table (`IMAGE-DATA`): for module atom `m` and function `fid`,
  the closure signature the runtime finds in the object's local fun rows (`programFuns`). What the
  loader reads (`LoadsImage.booting` boots with it, `META-LOAD`); `DriverAgrees` ties it to the
  compiled image. -/
  funs : FunSignatures := fun _ _ => none
  /-- The object's linked local fun rows with their FunT indices (`IMAGE-DATA`,
  `localFunIndexedRows`): `((xentry, num_free, mod_atom), new_index)`, the rows beamrt's
  `program::local_fun` looks a closure's x-entry up in (`Image.funIndexOf`, FUNINDEX-OF-IMAGE).
  `DriverAgrees` ties it to the compiled image. -/
  localFuns : List ((Nat × Nat × Nat) × Nat) := []
  /-- The primitive codes of the rows of `beamc_prim_table`, in row order (`IMAGE-DATA`, `programPrims`): what
  beamrt's `prim.rs` `descriptor` finds at row `desc`. `DriverAgrees` ties it to the compiled image. -/
  prims : List Nat := []
  /-- The `(size, indices)` payloads of `UpdateRecord` rows of `beamc_prim_table`, in row order (`IMAGE-DATA`,
  `programPrimPayloads`). -/
  primPayloads : List (Option (Nat × List Nat)) := []
  /-- The decoded `BinSegment` lists of `BsCreateBin` rows of `beamc_prim_table`, in row order (`IMAGE-DATA`,
  `programPrimBsPayloads`). -/
  primBsPayloads : List (Option (List BeamcProofs.Spec.BinSegment)) := []
  /-- The 8-byte exception class word of each `Raise` row of `beamc_prim_table`, in row order (`programPrimRaiseClasses`);
  `none` for every other opcode. -/
  primRaiseClasses : List (Option (BitVec 64)) := []
  /-- The text offset of `beamc_xret` (`SYM_XRET`), the return trampoline of the boot frame and of
  x-entry calls; `none` if the object defines no such symbol. -/
  xret : Option Nat := none
  /-- The object's literal symbols (`beamc_lit_n`, `encode::emit_data_tables`): each one's section
  index (`Image.secIdx`) and offset in it (`IMAGE-DATA`, `CompiledProgram.symbols`). Read from the object, never chosen by
  a proof. `DriverAgrees` does not tie it to the compiled image: the driver's entry glue
  (`obj_startup::replace`) shifts the `.rodata` symbols after a repacked table, so the written
  object's offsets differ from the image's (`LIT-SYMS-POST-GLUE`, closed by #1966 (`objlits`) with
  #1980 (area symbols in `dataSyms`, (1) proved on the written object)). Where the linker places them is `LoadsImage.linkData` (`TCB-LINK` `LINK-DATA`). -/
  dataSyms : String → Option (Nat × Nat) := fun _ => none
  /-- The object's data as the literal checks read it (`IMAGE-DATA`, read-only): the written
  object's data view (`objfile::data_view`'s `CompiledProgram`), or for the compiled image the image
  itself (`Image.ofProgram`). What `LitAreaLoaded` and `DriverAgrees`' `LitAgrees` read; nothing
  in the native semantics reads it. -/
  litProg : Option BeamcCore.Verify.encode.CompiledProgram := none

/-- The object data symbols `Image.dataSyms` keeps (TCB-LINK's clause LINK-DATA): the literal
symbols `beamc_lit_n` and the two literal-area symbols `beamc_pure_literals` (`.rodata`) and
`beamc_literal_storage` (`.bss`), whose final addresses `LitAreaLoaded` (LIT-VALUE-FROM-VERIFY (1))
reads (V5 review 12-18 14:25: without them `LinkData` links neither and the clause is unsatisfiable). -/
def Image.isDataSym (S : String) : Bool :=
  "beamc_lit_".isPrefixOf S || S == "beamc_pure_literals" || S == "beamc_literal_storage"

/-- A section's index in `Image.dataSyms` / `Linkage.dataBase`. -/
def Image.secIdx : BeamcCore.Verify.encode.SymSection → Nat
  | .Text => 0
  | .Rodata => 1
  | .Relro => 2
  | .Bss => 3

/-- The tables of a Rust `CompiledProgram` the `Image` reading uses (see the module doc). -/
structure CompiledTables where
  text : List Std.U8
  stackMaps : List beamc_core.abi.StackMapEntry
  redsSites : Option (List (Nat × Nat))
  exports : Option (List (Nat × Nat × Nat × Nat))
  atoms : Option (List String)
  relocs : List BeamcProofs.Sim.Reloc
  funcs : List (Nat × Nat × Nat) := []
  xret : Option Nat := none
  dataSyms : String → Option (Nat × Nat) := fun _ => none

/-- A compiled program as an `Image`: the first stack-map row and reduction site at an address,
and the x-entry of an export (`none` where it has none). -/
def Image.ofCompiled (t : CompiledTables) : Image where
  text := t.text
  stackMap pc := t.stackMaps.find? (fun e => e.pc_offset.val == pc)
  redsSites pc := ((t.redsSites.getD []).find? (fun s => s.1 == pc)).map (·.2)
  entries m f a :=
    ((t.exports.getD []).find? (fun e => e.1 == m && e.2.1 == f && e.2.2.1 == a)).bind
      (fun e => if e.2.2.2 = 0 then none else some e.2.2.2)
  relocs := t.relocs
  atoms := t.atoms.getD []
  funcs := t.funcs
  xret := t.xret
  dataSyms := t.dataSyms

/-- Little-endian `u32` at byte `i` of `bs` (`none` past the end). -/
def rdLe32 (bs : List Std.U8) (i : Nat) : Option Nat := do
  let b0 ← bs[i]?
  let b1 ← bs[i + 1]?
  let b2 ← bs[i + 2]?
  let b3 ← bs[i + 3]?
  pure (b0.val + 256 * b1.val + 65536 * b2.val + 16777216 * b3.val)

/-- The rows `(module, function, arity, xentry)` of a packed export table as the runtime reads
it (`beamc_export_table`: a count, a tag, then 24-byte rows `module, function, arity,
code offset, C-ABI offset, xentry`; the layout `encode::verify::meta::export_rows` checks). -/
def exportRows (t : List Std.U8) : Option (List (Nat × Nat × Nat × Nat)) := do
  let n ← rdLe32 t 0
  (List.range n).mapM fun k => do
    let r := 8 + 24 * k
    let m ← rdLe32 t r
    let f ← rdLe32 t (r + 4)
    let a ← rdLe32 t (r + 8)
    let x ← rdLe32 t (r + 20)
    pure (m, f, a, x)

/-- The tables of a `CompiledProgram` as the runtime reads them: the export table is read from
`.rodata` at the `beamc_export_table` symbol (the extracted `encode::verify::meta::table`, the
lookup the validator itself makes), the reduction sites are the validator's (`reds_sites`, which
`finish_checked` writes from `verify_encoded_layout`'s walk). A fixed definition: no proof
chooses how the validated output is read. -/
noncomputable def CompiledTables.ofProgram (out : BeamcCore.Verify.encode.CompiledProgram) :
    CompiledTables where
  text := out.text.val
  stackMaps := out.stack_maps.val
  redsSites := some (out.reds_sites.val.map fun s => (s.1.val, s.2.val))
  exports :=
    open Classical in
    if h : ∃ ab : Std.Usize × Std.Usize,
        BeamcCore.Verify.encode.verify.meta.table out beamc_core.abi.SYM_EXPORT_TABLE = ok (.Ok ab)
    then exportRows ((out.rodata.val.drop h.choose.1.val).take (h.choose.2.val - h.choose.1.val))
    else none
  atoms := some out.atom_table.val
  relocs := out.relocs.val
  funcs := out.funcs.val.map fun f => (f.xentry.val, f.mod_atom.val, f.arity.val)
  xret := (out.symbols.val.find? fun s =>
    s.name == "beamc_xret" && (match s.section with | .Text => true | _ => false)).map (·.offset.val)
  dataSyms S := (out.symbols.val.find? fun s =>
    s.name == S && Image.isDataSym S && (match s.section with | .Text => false | _ => true)).map
      fun s => (Image.secIdx s.section, s.offset.val)

/-! ## The local fun rows of a compiled program (`IMAGE-DATA`, F-A #1451) -/

/-- The little-endian `u32` at byte `i` of `t`, `0` past the end (`closure_rows::rd32`). -/
def rdv (t : List Std.U8) (i : Nat) : Nat := (rdLe32 t i).getD 0

/-- The `rows` local fun rows from byte `first` of `t`: `(xentry, num_free, mod_atom)` of each
28-byte `LocalFunEntry`. -/
def rowsOf (t : List Std.U8) (first rows : Nat) : List (Nat × Nat × Nat) :=
  (List.range rows).map fun r =>
    (rdv t (first + 28 * r), rdv t (first + 28 * r + 4), rdv t (first + 28 * r + 8))

/-- The free count of the closure of function `fid` in module `m` the runtime finds in the local fun
rows `rows`: the row with `fid`'s x-entry (`funcs`, by function index; `0` is no x-entry), if its
module is `m`. -/
def tailFuns (funcs : List BeamcCore.Verify.encode.CompiledFunc) (rows : List (Nat × Nat × Nat))
    (m fid : Nat) : Option Nat :=
  match funcs[fid]? with
  | none => none
  | some cf =>
    if cf.xentry.val = 0 then none else
    match rows.find? (fun r => r.1 == cf.xentry.val) with
    | none => none
    | some r => if r.2.2 = m then some r.2.1 else none

/-- The local fun rows of the reflection tail `t` (`table_rows`' format, `lf` the format word's
`LOCAL_FUNS` flag); `none` when `t` is not so shaped. A fixed reading: the extracted `table_rows`
on `t`, then `rowsOf`. -/
noncomputable def tailRowsOf (t : List Std.U8) (lf : Bool) : Option (List (Nat × Nat × Nat)) :=
  open Classical in
  if hb : t.length ≤ Usize.max then
    if hp : ∃ p : Std.Usize × Std.Usize,
        BeamcCore.Orch.closure_rows.table_rows (Slice.from t hb) lf = ok (some p) then
      some (rowsOf t hp.choose.1.val hp.choose.2.val)
    else none
  else none

/-- **The local fun rows of a compiled program's `.rodata`**, read as the runtime reads them: the
export table at the `beamc_export_table` symbol (`meta::table`, as `CompiledTables.ofProgram`
reads the exports), its header's format word (`rdLe32` at `+ 4`: `REFLECTION` set, the
displacement `fmt % 2^31 - fmt % 8` to the reflection tail, `LOCAL_FUNS` the low bit), the tail
from there to the end of `.rodata`, and its rows (`tailRowsOf`). A fixed definition of `out`:
no proof chooses how it is read. -/
noncomputable def localFunRows (out : BeamcCore.Verify.encode.CompiledProgram) :
    Option (List (Nat × Nat × Nat)) :=
  open Classical in
  if h : ∃ ab : Std.Usize × Std.Usize,
      BeamcCore.Verify.encode.verify.meta.table out beamc_core.abi.SYM_EXPORT_TABLE = ok (.Ok ab) then
    match rdLe32 out.rodata.val (h.choose.1.val + 4) with
    | none => none
    | some fmt =>
      if fmt / 2 ^ 31 = 1 then
        tailRowsOf (out.rodata.val.drop (h.choose.1.val + (fmt % 2 ^ 31 - fmt % 8))) (fmt % 8 = 1)
      else none
  else none

/-- The FunT index (`new_index`, bytes 20..24) of each of the `rows` local fun rows from byte
`first` of `t`, in row order (`closure_rows::check_linked_indices` reads it at `at + 20`). -/
def rowIndicesOf (t : List Std.U8) (first rows : Nat) : List Nat :=
  (List.range rows).map fun r => rdv t (first + 28 * r + 20)

/-- The local fun rows of the reflection tail `t` with each row's FunT index (`rowsOf` zipped with
`rowIndicesOf`), read as `tailRowsOf` reads them. -/
noncomputable def tailIndexedRowsOf (t : List Std.U8) (lf : Bool) :
    Option (List ((Nat × Nat × Nat) × Nat)) :=
  open Classical in
  if hb : t.length ≤ Usize.max then
    if hp : ∃ p : Std.Usize × Std.Usize,
        BeamcCore.Orch.closure_rows.table_rows (Slice.from t hb) lf = ok (some p) then
      some ((rowsOf t hp.choose.1.val hp.choose.2.val).zip
        (rowIndicesOf t hp.choose.1.val hp.choose.2.val))
    else none
  else none

/-- **The local fun rows of a compiled program's `.rodata` with their FunT indices**, read as
`localFunRows` reads them. -/
noncomputable def localFunIndexedRows (out : BeamcCore.Verify.encode.CompiledProgram) :
    Option (List ((Nat × Nat × Nat) × Nat)) :=
  open Classical in
  if h : ∃ ab : Std.Usize × Std.Usize,
      BeamcCore.Verify.encode.verify.meta.table out beamc_core.abi.SYM_EXPORT_TABLE = ok (.Ok ab) then
    match rdLe32 out.rodata.val (h.choose.1.val + 4) with
    | none => none
    | some fmt =>
      if fmt / 2 ^ 31 = 1 then
        tailIndexedRowsOf (out.rodata.val.drop (h.choose.1.val + (fmt % 2 ^ 31 - fmt % 8))) (fmt % 8 = 1)
      else none
  else none

/-- The local fun signature table of a compiled program (`IMAGE-DATA`, `Image.funs`), keyed as the
runtime names a closure: by module atom `m` and FunT index `index` (`new_index`, the identity
`beamrt_make_fun` gives a closure, `FunRef.local m index`). The first linked local fun row of module
`m` with FunT index `index` (`localFunIndexedRows`), with `n` free variables, and the function whose
x-entry the row names, its arity less `n` user arguments. -/
noncomputable def programFuns (out : BeamcCore.Verify.encode.CompiledProgram) : FunSignatures :=
  fun m index => do
    let rows ← localFunIndexedRows out
    let row ← rows.find? fun r => r.1.2.2 == m && r.2 == index
    let cf ← out.funcs.val.find? fun cf => cf.xentry.val != 0 && cf.xentry.val == row.1.1
    pure ⟨cf.arity.val - row.1.2.1, row.1.2.1⟩

/-- The primitive codes of the rows of a `beamc_prim_table`: the header's row count, then 16-byte rows, the
opcode first (`PrimTableEntry`; the layout `lits::check_prims` checks). -/
def primRowsOf (t : List Std.U8) : List Nat :=
  (List.range (rdv t 0)).map fun r => rdv t (8 + 16 * r)

/-- Little-endian 64-bit word read from a byte list. -/
def rdv64 (t : List Std.U8) (off : Nat) : BitVec 64 :=
  BitVec.ofNat 64 (rdv t off + rdv t (off + 4) * 2 ^ 32)

/-- The 8-byte exception class word of each `Raise` row (opcode 23, payload length 8) of a `beamc_prim_table`. -/
def primRaiseClassesOf (t : List Std.U8) : List (Option (BitVec 64)) :=
  let rows := rdv t 0
  (List.range rows).map fun r =>
    if rdv t (8 + 16 * r) == 23 && rdv t (8 + 16 * r + 8) == 8 then
      some (rdv64 t (8 + 16 * rows + rdv t (8 + 16 * r + 4)))
    else none

/-- **The exception class words of `Raise` rows in a compiled program's `.rodata`** (`Image.primRaiseClasses`). -/
noncomputable def programPrimRaiseClasses (out : BeamcCore.Verify.encode.CompiledProgram) : List (Option (BitVec 64)) :=
  open Classical in
  if h : ∃ ab : Std.Usize × Std.Usize,
      BeamcCore.Verify.encode.verify.meta.table out beamc_core.abi.SYM_PRIM_TABLE = ok (.Ok ab) then
    primRaiseClassesOf ((out.rodata.val.drop h.choose.1.val).take (h.choose.2.val - h.choose.1.val))
  else []

/-- **The primitive codes of a compiled program's `.rodata`** (`Image.prims`), read at the `beamc_prim_table` symbol.
A fixed definition of `out`: no proof chooses how it is read. -/
noncomputable def programPrims (out : BeamcCore.Verify.encode.CompiledProgram) : List Nat :=
  open Classical in
  if h : ∃ ab : Std.Usize × Std.Usize,
      BeamcCore.Verify.encode.verify.meta.table out beamc_core.abi.SYM_PRIM_TABLE = ok (.Ok ab) then
    primRowsOf ((out.rodata.val.drop h.choose.1.val).take (h.choose.2.val - h.choose.1.val))
  else []

/-- The `(size, indices)` payload of row `r` of a `beamc_prim_table` when its opcode is `10` (`UpdateRecord`:
`u32 size, u32 inplace, u32 count, count × u32 idx`). -/
def primPayloadAt (t : List Std.U8) (r : Nat) : Option (Nat × List Nat) :=
  let e := 8 + 16 * r
  if rdv t e == 10 then
    let off := rdv t (e + 4)
    let len := rdv t (e + 8)
    let p := 8 + 16 * rdv t 0 + off
    let sz := rdv t p
    let n := rdv t (p + 8)
    if 12 + 4 * n ≤ len then
      some (sz, (List.range n).map fun k => rdv t (p + 12 + 4 * k))
    else none
  else none

/-- The `UpdateRecord` payloads of the rows of a `beamc_prim_table`, in row order. -/
def primPayloadsOf (t : List Std.U8) : List (Option (Nat × List Nat)) :=
  (List.range (rdv t 0)).map fun r => primPayloadAt t r

/-- **The `UpdateRecord` payloads of a compiled program's `.rodata`** (`Image.primPayloads`), read at the
`beamc_prim_table` symbol. -/
noncomputable def programPrimPayloads (out : BeamcCore.Verify.encode.CompiledProgram) :
    List (Option (Nat × List Nat)) :=
  open Classical in
  if h : ∃ ab : Std.Usize × Std.Usize,
      BeamcCore.Verify.encode.verify.meta.table out beamc_core.abi.SYM_PRIM_TABLE = ok (.Ok ab) then
    primPayloadsOf ((out.rodata.val.drop h.choose.1.val).take (h.choose.2.val - h.choose.1.val))
  else []

/-- Decode one encoded `BsSegment` (`kind, unit, flags, bytes`) into `Spec.BinSegment`. -/
def bsSegmentOfCode (kind unit flags : Nat) (bytes : List UInt8) : Option BeamcProofs.Spec.BinSegment :=
  let endian : BeamcProofs.Spec.Endian :=
    if flags.testBit 1 || flags.testBit 4 then .little else .big
  match kind with
  | 0 => some (.integer (.fromOperand unit) endian)
  | 1 => some (.float (.fromOperand unit) endian)
  | 2 => some (.bits (if flags.testBit 8 then .wholeFromOperand unit else .fromOperand unit))
  | 3 => some .utf8
  | 4 => some (.utf16 endian)
  | 5 => some (.utf32 endian)
  | 6 =>
    if bytes.length < 2 ^ 32 ∧ (bytes.length * 8) % max 1 unit = 0 then
      some (.string bytes)
    else none
  | 7 => some (.bits (.wholeFromOperand unit))
  | 8 => some (.bits (.wholeFromOperand unit))
  | _ => none

/-- Decode `n` encoded `BsSegment` records starting at byte offset `p` within `t` (bounded by `stop`). -/
def decodeBsSegments (t : List Std.U8) (p stop : Nat) : Nat → Option (List BeamcProofs.Spec.BinSegment)
  | 0 => some []
  | n + 1 =>
    if p + 16 ≤ stop then
      let kind := rdv t p
      let unit := rdv t (p + 4)
      let flags := rdv t (p + 8)
      let blen := rdv t (p + 12)
      let pad := (4 - blen % 4) % 4
      let next := p + 16 + blen + pad
      if next ≤ stop then
        let bytes := ((t.drop (p + 16)).take blen).map fun b => UInt8.ofNat b.val
        match bsSegmentOfCode kind unit flags bytes, decodeBsSegments t next stop n with
        | some seg, some rest => some (seg :: rest)
        | _, _ => none
      else none
    else none

/-- The `BsCreateBin` payload at row `r` of a `beamc_prim_table` (`None` for any other opcode). -/
def primBsPayloadAt (t : List Std.U8) (r : Nat) : Option (List BeamcProofs.Spec.BinSegment) :=
  let e := 8 + 16 * r
  if rdv t e == 48 then
    let off := rdv t (e + 4)
    let len := rdv t (e + 8)
    let p := 8 + 16 * rdv t 0 + off
    if 8 ≤ len then
      let n := rdv t (p + 4)
      decodeBsSegments t (p + 8) (p + len) n
    else none
  else none

/-- The `BsCreateBin` payloads of the rows of a `beamc_prim_table`, in row order. -/
def primBsPayloadsOf (t : List Std.U8) : List (Option (List BeamcProofs.Spec.BinSegment)) :=
  (List.range (rdv t 0)).map fun r => primBsPayloadAt t r

/-- **The `BsCreateBin` payloads of a compiled program's `.rodata`** (`Image.primBsPayloads`), read at the
`beamc_prim_table` symbol. -/
noncomputable def programPrimBsPayloads (out : BeamcCore.Verify.encode.CompiledProgram) :
    List (Option (List BeamcProofs.Spec.BinSegment)) :=
  open Classical in
  if h : ∃ ab : Std.Usize × Std.Usize,
      BeamcCore.Verify.encode.verify.meta.table out beamc_core.abi.SYM_PRIM_TABLE = ok (.Ok ab) then
    primBsPayloadsOf ((out.rodata.val.drop h.choose.1.val).take (h.choose.2.val - h.choose.1.val))
  else []

/-- **The certified run's image**: the validated `CompiledProgram` (`finish_checked`'s output)
read as an `Image`. -/
noncomputable def Image.ofProgram (out : BeamcCore.Verify.encode.CompiledProgram) : Image :=
  { Image.ofCompiled (CompiledTables.ofProgram out) with
    funs := programFuns out
    localFuns := (localFunIndexedRows out).getD []
    prims := programPrims out
    primPayloads := programPrimPayloads out
    primBsPayloads := programPrimBsPayloads out
    primRaiseClasses := programPrimRaiseClasses out
    litProg := some out }

/-- **The FunT index of function `g`'s closures in the object** (FUNINDEX-OF-IMAGE): the
`new_index` of the linked local fun row at `g`'s x-entry (`Image.funcs`), as beamrt's
`program::local_fun` finds it (its key is `(x-entry offset, nfree)`; a lambda has one free count,
and `check_linked_indices` fixed every row's index and free count to the FunT's,
`LinkedRowsChecked`). `none` when `g` is no lambda of the object. -/
def Image.funIndexOf (obj : Image) (g : Nat) : Option Nat := do
  let f ← obj.funcs[g]?
  let row ← obj.localFuns.find? fun r => r.1.1 == f.1
  pure row.2

/-- **The primitive a descriptor word names in the object** (PRIM-OF-IMAGE): the code of that row of its
primitive table, `none` past the last row (beamrt's `descriptor`: `desc >= count`). -/
def Image.primOf (obj : Image) (w : Nat) : Option Nat := obj.prims[w]?

/-- **The `UpdateRecord` payload of a descriptor word in the object**. -/
def Image.primUpdateRecordOf (obj : Image) (w : Nat) : Option (Nat × List Nat) :=
  (obj.primPayloads[w]?).join

/-- **The `BsCreateBin` payload of a descriptor word in the object**. -/
def Image.primBsCreateBinOf (obj : Image) (w : Nat) : Option (List BeamcProofs.Spec.BinSegment) :=
  (obj.primBsPayloads[w]?).join

/-- **The exception class word of a `Raise` descriptor row in the object.** -/
def Image.primRaiseClass (obj : Image) (w : Nat) : Option (BitVec 64) := (obj.primRaiseClasses[w]?).join

/-- **The object's lambda table** (`LoadsImage.lambdas`): the x-entry of the lambda of module atom `m`
and FunT index `index` with `arity` arguments and `n` captures, `none` when the object has no such
lambda. The first linked local fun row with that module, index and free count (`Image.localFuns`, the
key `programFuns` reads and beamrt's descriptor carries), provided the object's function table has a
function of module `m` and `arity + n` parameters at the row's x-entry, which is not `0`. -/
def Image.lambdaCode (obj : Image) (m index arity n : Nat) : Option UInt64 := do
  let row ← obj.localFuns.find? fun r => r.1.2.2 == m && r.2 == index && r.1.2.1 == n
  let f ← obj.funcs.find? fun f => f.1 != 0 && f.1 == row.1.1 && f.2.1 == m && f.2.2 == arity + n
  if f.1 < 2 ^ 64 then pure (UInt64.ofNat f.1) else none

/-- The production functions that are not extracted yet, as explicit parameters of the
top-level theorem. Each stands for one Rust function; that it *is* that function is a `META`
obligation (no Lean object to state it against), counted by `top-obligations.sh`. What they must
satisfy is stated as Lean obligations (`EndToEndObligations.driver`); `compileProgram` itself is
the extracted orchestration at the production `PipelineEnds` (`Production.compileProgram`). -/
structure Production where
  /-- The state of the production `PipelineEnds` instance (`ProductionEnds`,
  `crates/beamc-core/src/lib.rs`: the module reflections recorded so far). -/
  Ends : Type
  /-- The production ends of `compile_program_with`: `record` keeps a module's reflection
  (`ModuleReflection::from_parts`), `extra_external` is `module_reflection::reflected_fun_ids_for_low`,
  `encode` is `encode::encode_program_witness` and `reflection` is
  `module_reflection::reflection_parts`. Untrusted: `compile_program_with` validates their
  encoding itself (`finish_checked`: `verify_encoded_layout`) and links their reflection table
  itself (`link_reflection`), both extracted. -/
  ends : BeamcCore.Orch.PipelineEnds Ends
  /-- `ProductionEnds` before the first module (no reflection recorded). -/
  ends0 : Ends
  /-- The driver's module order: after decoding, `beamc-driver` sorts the input modules by name
  (`canonical_module_order` / `CanonicalInputs::new`, `crates/beamc-driver/src/lib.rs`; on_load
  modules keep their input order among themselves) and compiles them in that order. Not
  extracted: `ASSUMED-DRIVER` row `META-DRIVER-ORDER`. -/
  canonicalOrder : List (Slice Std.U8) → List (Slice Std.U8)
  /-- The reordering is a permutation, so the conclusion is about the same set of modules
  (that it is exactly `canonical_module_order` is `META-DRIVER-ORDER`). -/
  canonicalOrder_perm : ∀ raw, (canonicalOrder raw).Perm raw
  /-- The production `beamc-driver` (`pipeline.rs`, `v3_cache`, `backend_cache`, `obj_*`): the
  sections it writes, after the system linker and the runtime loader. -/
  driver : List (Slice Std.U8) → Target → witness.ProgramWitness → Option Image

/-- The raw modules as `compile_program` reads them (`SliceModules`, `crates/beamc-core/src/lib.rs`:
a slice of slices, by index; not extractable, `META-EXTRACT-ORCH`). -/
def listModules : BeamcCore.Orch.RawModules (List (Slice Std.U8)) where
  count l := if l.length < 2 ^ UScalarTy.Usize.numBits then ok ⟨BitVec.ofNat _ l.length⟩
    else fail .integerOverflow
  module l i := match l[i.val]? with
    | some m => ok m
    | none => fail .arrayOutOfBounds

/-- The extracted orchestration `compile_program_with` (`BeamcCore/Orch`) in build mode `mode` at
the production ends; `Ok` image or `none` (`beamc_core::compile_program` is the production mode,
`0`). -/
noncomputable def Production.compileProgram (prod : Production) (mode : Std.U64)
    (raw : List (Slice Std.U8)) (target : Target) (witness : witness.ProgramWitness) :
    Option Image :=
  open Classical in
  if h : ∃ out e, BeamcCore.Orch.compile_program_with listModules prod.ends raw target witness
      mode prod.ends0 = ok (.Ok out, e) then some (Image.ofProgram h.choose) else none

/-- **The linked local fun rows were checked against the FunT** (`compile_program_with` after
`finish_checked`, FUNINDEX-OF-IMAGE / IMAGE-FUNS, fail closed): the FunT index and free-count tables
of the Mach program's functions (`fun_keys`, `fun_index_table` on the lifted beam program) and
`check_linked_indices` of `out`'s rows against them returned `true`; and `check_linked_keys_unique`
(CLOSURE-KEY-UNIQUE: no two rows carry the same module atom and FunT index) returned `true`. -/
def LinkedRowsChecked (beam : BeamcCore.Lift.beam.BeamProgram)
    (mach : BeamcCore.Mach.mach.PhysMachProgram) (out : BeamcCore.Verify.encode.CompiledProgram) :
    Prop :=
  ∃ keys fi ff, BeamcCore.Orch.fun_keys mach = ok keys ∧
    BeamcCore.Orch.ssa.program.fun_index_table beam (alloc.vec.Vec.deref keys) = ok (.Ok (fi, ff)) ∧
    BeamcCore.Orch.closure_rows.check_linked_indices out (alloc.vec.Vec.deref fi)
      (alloc.vec.Vec.deref ff) = ok true ∧
    BeamcCore.Orch.closure_rows.check_linked_keys_unique out = ok true

/-- The end of a `compile_program_with` run in build mode `mode` at the production ends, from the
ends' state `eR` after every module: `finish_checked` (the ends' encoding of `mach`, validated by
the extracted `verify_encoded_layout`, in the certified build `verify_encoded_layout_certified`, and the reflection table linked by the extracted `link_reflection`)
returned `out`, `img` is `out` read as an `Image` (`Image.ofProgram`, fixed), and `out`'s linked
local fun rows passed `check_linked_indices` (`LinkedRowsChecked`). -/
def Production.Finished (prod : Production) (mode : Std.U64) (eR : prod.Ends)
    (beam : BeamcCore.Lift.beam.BeamProgram)
    (mach : BeamcCore.Mach.mach.PhysMachProgram) (target : Target) (img : Image) (e1 : prod.Ends) :
    Prop :=
  ∃ out, BeamcCore.Orch.finish_checked prod.ends eR mach target (certified mode) = ok (.Ok out, e1) ∧
    img = Image.ofProgram out ∧ LinkedRowsChecked beam mach out

/-- A contiguous byte sequence at an address (`X86BytesAt` for any architecture). -/
def BytesAt (code : List Std.U8) (pc : Nat) (bs : List Std.U8) : Prop :=
  ∃ pre post, code = pre ++ bs ++ post ∧ pre.length = pc

/-! ## The source program -/

open Classical in
/-- The literal values of module `i`, decoded from its `LitT` table by the extracted ETF decoder
(`Frontend.literalValues`). A table the decoder rejects gives `[]`; on a compiled program that
case does not occur (`CompileSpec.literals_decode`). -/
noncomputable def moduleLiterals (link : Frontend.Linkage) (modules : List beamc_core.beam.BeamModule)
    (i : Nat) : List (Option FullVal) :=
  match modules[i]? with
  | some m =>
    if decoded : ∃ values, Frontend.literalValues link m.literals.val = ok values then
      Classical.choose decoded
    else []
  | none => []

/-- The linked BEAM program: every decoded module projected by the reference front end, with
its decoded literals, and its local closures named as the lifter names them
(`LiftSourceNames.canonicalModules`). -/
def SourceProgramOf (link : Frontend.Linkage) (beam : BeamcCore.Lift.beam.BeamProgram)
    (source : LiftGuard.SourceProgram) : Prop :=
  ∃ plan raw names, BeamcCore.Lift.ssa.program.lift_prepare beam = ok (.Ok plan) ∧
    LiftSourceNames.projectModules link plan (moduleLiterals link beam.modules.val) =
      some (raw, names) ∧
    source = LiftSourceNames.canonicalModules names raw

/-- The source program of raw module bytes: decode every module (and take its reflection
chunks, as `compile_program` does), then `SourceProgramOf`. Determined by `raw` and `link`. -/
def SourceOfModules (link : Frontend.Linkage) (raw : List (Slice Std.U8))
    (source : LiftGuard.SourceProgram) : Prop :=
  ∃ beam : BeamcCore.Lift.beam.BeamProgram,
    List.Forall₂ (fun r m => ∃ decoded, beamc_core.beam.decode_module r = ok (.Ok decoded) ∧
      m = stripReflection decoded) raw beam.modules.val ∧
    SourceProgramOf link beam source

/-- The source process starts the exported function `call` with its arguments. -/
def SourceBoot {World : Type} (source : LiftGuard.SourceProgram) (call : ExportedCall)
    (process : Process World) (start : State World) : Prop :=
  ∃ pc, source.tables.exports call.modAtom call.funAtom call.args.length = .function pc ∧
    start = State.initial ⟨call.modAtom, pc⟩ process call.args

/-- **The source has defined behavior** (CompCert's "safe source"): no run from `start` reaches a
state the BEAM semantics gives no transition (`TracedStep.stuck`). In `FullBeam`, a primitive
applied to operands of the wrong shape is stuck (`FullPrim.lean:287-292`: `tupleGet` of a
non-tuple or an index out of range, `consHead` / `consTail` of a non-list, all other
mismatches `:435`; `FullBeamSpec.lean:47-48` turns `.malformed` into `.stuck`), as is reading
an undefined register. The theorem therefore says nothing about a `.beam` file that would
make the BEAM loader or interpreter fail on such an operation, for example one built by hand
to read a tuple element of a list: the compiler may lift `get_tuple_element` / `get_list` /
`get_hd` to unchecked reads. -/
def SourceSafe {World : Type} (runtime : Runtime World) (source : LiftGuard.SourceProgram)
    (start : State World) : Prop :=
  ∀ fuel, (TracedStep.run (LiftGuard.sourceStep runtime source) fuel start).2 ≠ none

/-! ## The native machine -/

/-- The trusted model of everything that is not compiled code: the runtime's event ABI
(BIF calls, GC, sends and receives, exits), the BIF oracle and scheduler (`runtime`), the atom
namespace (`link`) and the loader that starts a process at an exported function (`boot`).

Its contract with the compiled code is `R-GC-1` and the `R-RT-*` entries of
`proofs/README.md` ("Runtime assumptions"). -/
structure NativeModel (St World : Type) where
  abi : EventABI St World
  runtime : Runtime World
  link : Frontend.Linkage
  boot : Image → ExportedCall → Process World → EventState St World → Prop

/-- **The trusted runtime model is coherent with the runtime oracle** (explicit premise of the
top-level theorems; it replaces a silent assumption of `TCB-ORACLE`). The native side's message
events go through the ABI relation `abi.otherEvent`, the source's through `runtime.send` and the
mailbox, so the two must agree:
* a native send changes the world exactly as `runtime.send` does and is accepted by it;
* taking a message out of the mailbox (`evRecv`) leaves the world unchanged, as in the source
  (`Prim.eval` of `.removeMessage`): arrivals happen only at a look (`Runtime.look`: `loop_rec`,
  the marker reserve, a poll of a wait);
* calls through `apply` / a fun (`evApply`, `evFunCall`) leave the world unchanged.
The arrival of messages while waiting (`Runtime.waitIn`: one `runtime.look`, its world read with
`runtime.expired`) has no native event of its own: the native wait is the row `RowSem.recvWait` of
`MachEv.abiTable`, and `WorldAhead.Ahead.recvWait` proves that one native poll suspends, times out or scans again
exactly where one `Runtime.waitIn` does. So it needs no clause here; that the timeout word is one the source accepts
is owed by `CUT-UNADMITTED-ROWS`. -/
def NativeModel.Coherent {St World : Type} (model : NativeModel St World) : Prop :=
  (∀ s pid destination message world next t,
    model.abi.otherEvent s (.evSend pid destination message) world next t →
      ∃ value, model.runtime.send world pid destination message = (.returned value, next)) ∧
  (∀ s pid message world next t,
    model.abi.otherEvent s (.evRecv pid message) world next t → next = world) ∧
  (∀ s event world next t, model.abi.otherEvent s event world next t →
    (match event with | .evApply .. | .evFunCall .. => True | _ => False) → next = world)

/-- **The runtime interns its well-known atoms after the loader's table** (explicit premise of
the top-level theorems, `META-RT` class: guaranteed by the runtime loader, not proved). Every atom
id the runtime model carries as a field (`erlang` and `load_nif`, which the BIF registry and
`atom!` look up by name, `try_clause`, `EXIT`, `infinity`, `timeout_value`, `all`, `badfield`,
`novalue`) is the linked table's id for that name where the table has it, and otherwise lies past
the table, so it never names another atom of the program. It is `Spec.RuntimeAtomsAgree` at
`model.link.names`, the same clause the generic lift hop's `Setting` uses (one copy in the
repository); beamrt's `atom::tests::runtime_model_atoms_agree_with_the_program_table` checks it. -/
def NativeModel.InternedAtomsAgree {St World : Type} (model : NativeModel St World) : Prop :=
  RuntimeAtomsAgree model.link.names model.runtime

/-- One native step: an instruction, a reduction check at a site of the image, or a runtime
event. -/
abbrev NativeEdge {World : Type} (isa : Spec.Mach.LTS) (reds : RedsBackend isa.St)
    (model : NativeModel isa.St World) (obj : Image) :=
  EventEdge isa model.abi model.runtime reds obj.redsSites

/-- An infinite native execution: `states n` steps to `states (n + 1)` emitting `events n`. -/
def NativeInfiniteRun {S World : Type} (edge : EventState S World → Trace → EventState S World → Prop)
    (native : EventState S World) (states : Nat → EventState S World) (events : Nat → Trace) : Prop :=
  states 0 = native ∧ ∀ n, edge (states n) (events n) (states (n + 1))

/-- A run from `start` reaches a step that blocks (`TracedStep.blocked`: a receive with no message
and no timeout), having emitted `events`, the blocking step's own events included. In this
single-process semantics a blocked run is observed up to the block; resumption by the scheduler
is outside it (`LIVENESS-RESUME`). -/
def BlocksAfter {S : Type} (step : S → TracedStep S) (start : S) (events : Trace) : Prop :=
  ∃ fuel pre s tr t, TracedStep.run step fuel start = (pre, some (.inr s)) ∧
    step s = .blocked tr t ∧ events = pre ++ tr

/-- What an infinite execution emitting `events` must correspond to in a run of `step` from
`start`: an infinite run with the same language-level events, or a run that blocks after
emitting exactly the language-level events the execution emits. -/
def DivergeMatch {S : Type} (step : S → TracedStep S) (start : S) (events : Nat → Trace) : Prop :=
  (∃ originStates originEvents, InfiniteRun step start originStates originEvents ∧
    ∀ visible, VisiblePrefix originEvents visible ↔ VisiblePrefix events visible) ∨
  ∃ blocked, BlocksAfter step start blocked ∧
    ∀ visible, VisiblePrefix events visible ↔ visible <+: eraseInternalEvents blocked

/-- **The conclusion.** Every native execution from `native` emits, up to the internal events
`eraseInternalEvents` drops (scheduler yields, GC safepoint checks and the call-path markers of
dynamic calls, `evApply` / `evFunCall`: only world interactions and results are observed), a prefix
of what some source execution from `start` emits; a native exit
or return not marked killed (`EventFinal`) is reached by a source run with the same result and the
same events; the native
machine never gets stuck (every reachable state steps, ends, or is a fail-stop state of the
runtime, `EventABI.failStopAt`, where the whole instance ends after the events emitted so far,
or an end of this process caused by the environment or a resource, `EventABI.envEndAt` (ENV-END):
a stack exhaustion at a grow call (`system_limit`) or an exit signal the runtime fetched for this
process, at a runtime call that may exit or at the return landing (the process returns while it
holds one, `ReturnLanding.killed`); the instance runs on. Both are covered by `prefixes`
only: the source has no such end, and the theorem says nothing after it. A kill does not change
`prefixes`: every observable event the native code emitted up to the kill appears, in order, in
a prefix of a source run's trace. So for a run that starts with a fetched exit
(`Runtime.fetchedExit`) nothing is said of the result it returns with; a certified x86-64 run that
starts without one lands unmarked, with a result: `landing_alive_x86`, and `landing_alive_x86_cut`
for a CUT build); and an
infinite native execution
is matched by an infinite source run with the same language-level events, or by a source run that
blocks after emitting exactly those events (`DivergeMatch`). So a native run cannot go silent
while the source would emit more or terminate.

The four kinds of source run are all compatible with the conclusion: a terminating source
(`terminal`), a diverging one (`diverges`, left), one that blocks (`diverges`, right: the native
process may wait in a loop that emits nothing visible) and one that gets stuck (excluded by
`SourceSafe`). `Top/Witness.lean` checks the blocking case on a minimal instance. -/
structure NativeRefines {S World : Type} (edge : EventState S World → Trace → EventState S World → Prop)
    (abi : EventABI S World) (native : EventState S World)
    (step : State World → TracedStep (State World)) (start : State World) : Prop where
  prefixes : ∀ trace reached, EventPath edge native trace reached →
    ∃ fuel, eraseInternalEvents trace <+: eraseInternalEvents (TracedStep.run step fuel start).1
  terminal : ∀ trace reached last final, EventPath edge native trace reached →
    EventFinal abi reached last final →
    ∃ fuel events, TracedStep.run step fuel start = (events, some (.inl final)) ∧
      eraseInternalEvents events = eraseInternalEvents (trace ++ last)
  progress : ∀ trace reached, EventPath edge native trace reached →
    (∃ events next, edge reached events next) ∨ (∃ last final, EventFinal abi reached last final) ∨
        abi.failStopAt reached.cpu ∨ ∃ e, abi.envEndAt reached.cpu reached.world e
  diverges : ∀ states events, NativeInfiniteRun edge native states events →
    DivergeMatch step start events

end BeamcProofs.Top
