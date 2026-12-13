/-
Everything the top-level theorem (`BeamcProofs/Top.lean`) still assumes, one named field per
open step. The proof of the theorem only composes these fields with proved theorems.

Field docstrings start with a tag that `proofs/scripts/top-obligations.sh` counts:
* `[O]` an obligation: a proposition nobody has proved yet, with its owner and the PR or
  checker expected to remove it;
* `[W]` a witness: data chosen by whoever discharges the obligations (placements, linked
  programs, per-function tables). Witnesses are not assumptions;
* `[G]` a sub-goal: a proposition consumed only as an input of a composition obligation
  (`BACKEND-COMPOSE`). OPEN TOTAL lists it apart (proving it does not close `BACKEND-COMPOSE`),
  but the F0 headline (`f0_end_to_end`) counts it as an open field like `[O]`: the F0 instance is
  done only when every `[O]` and `[G]` field is supplied;
* `[S]` a sub-structure, `[D]` a deliverable of `BACKEND-COMPOSE`.

Obligations are per compilation: a translation validator run by the compiler discharges such a
field for every program it accepts once its soundness theorem is proved.
-/
import BeamcProofs.Top.Resumable
import BeamcProofs.Refine.Stage
import BeamcProofs.Sim.SsaToMach.GCBridge
import BeamcProofs.Opt.Extracted.ScalarPostStaticStage
import BeamcProofs.Top.Fragment
import BeamcProofs.Top.F0.External
import BeamcProofs.Top.F0.RuntimeLinked
import BeamcProofs.Top.EnvBlock

namespace BeamcProofs.Top

open Aeneas Aeneas.Std Result
open BeamcCore.Opt BeamcCore.Mach BeamcCore.LowerRt
open BeamcProofs.Spec FullMachine
open BeamcProofs.Sim
open BeamcProofs.Sim.BeamToSsa
open BeamcProofs.Sim.EndToEnd
open BeamcProofs.Opt.FullPassSound (ExportedCall ProgramPipelineSound ProgramReachable InfiniteRun
  VisiblePrefix InfiniteTraceRefinesAt eraseRuntimeEvents)
open BeamcProofs.Opt.Extracted

/-! ## The backend -/

variable {World : Type}

/-- The ops `ENCODE` speaks about: those whose meaning is a straight-line machine-state effect
modelled by `effOp`. Excluded, and accounted for elsewhere in `top-obligations.sh`:
* control (`Label`, `Jmp`, `Jcc`): their production bytes come after branch relaxation and
  pair fusion, and their meaning is a control transfer;
* calls, runtime calls, frames, returns and traps (`CallFunc`, `CallRt`, `TailJmpFunc`,
  `GrowStack`, `FrameEnter`, `FrameExit`, `Ret`, `Trap`, `CallInd`, `TailJmpInd`): their meaning
  is part of the Mach event semantics `MachEv` (G1) in `BACKEND-COMPOSE`;
* data ops whose effect reads the function's constants (`EnvEffectOp`: `DivRem`, `LeaSym`,
  `PrimDesc`, `FloatNeg`), whose block lemmas need the env premise (see there).
Every other op has the identity effect (`effOp_of_not_effectOp`). All excluded ops are counted
by `top-obligations.sh`. -/
def EffectOp : beamc_core.mach.MachOp → Prop
  | .MovRR .. | .MovRI .. | .Load .. | .Store .. | .Lea .. | .AluRR .. | .AluRI .. | .MulOvf ..
  | .Shift .. | .Bswap .. | .RorRI .. | .FloatBin .. | .FloatSqrt .. | .IntToFloat ..
  | .FloatToInt .. | .CmpRR .. | .CmpRI .. | .SetCC .. | .LoadIdx .. | .FloatCmp .. => True
  | _ => False

/-- Data ops whose `effOp` reads the function's constants (`MState.env`: the `DivRem` and
`FloatNeg` target configurations, `syms`, `prims`). Their block lemmas (`x86_divrem_block`,
`x86_leaSym_block`, `x86_primDesc_block`, `x86_emit_floatNeg` and the AArch64 ones, listed as `EncodedPatchedX86` / `EncodedPatchedA64`)
are enabled by the env agreeing with the target and the image's patched fields, and `LeaSym`'s
depends on its address. `block` below is position-free with `EffPre` only, and `RegsRel*` does
not constrain `m.env`, so these ops stay out of `EffectOp` (an `ENCODE` over them could not be
met) until `block` carries the position and that agreement. Counted apart by
`top-obligations.sh`. -/
def EnvEffectOp : beamc_core.mach.MachOp → Prop
  | .DivRem .. | .LeaSym .. | .PrimDesc .. | .FloatNeg .. => True
  | _ => False

/-- `EffectOp` and `EnvEffectOp` are exactly where `effOp` is not the identity's default case:
every other op has the identity effect. -/
theorem effOp_of_not_effectOp {op : beamc_core.mach.MachOp} (h : ¬ EffectOp op)
    (h' : ¬ EnvEffectOp op) : effOp op = id := by
  funext m
  cases op <;> first | rfl | exact absurd trivial h | exact absurd trivial h'

/-- The pieces of the SSA → Mach → bytes hop that can be stated today on the extracted
`lower_rt` / `mach` outputs and the encoder's image. `block code pc op` says the bytes at `pc`
implement the straight-line effect of `op` (`BlockX86` / `BlockA64` of `effOp op`); its
coverage grows with the per-op ISA lemmas, not with a fragment predicate. -/
structure BackendParts (isa : Spec.Mach.LTS) (reds : RedsBackend isa.St)
    (model : NativeModel isa.St World) (block : List Std.U8 → Nat → beamc_core.mach.MachOp → Prop)
    (envBlock : BeamcCore.Mach.mach.PhysMachProgram → List Std.U8 → List BeamcProofs.Sim.Reloc → Nat → beamc_core.mach.MachOp → Prop)
    (st : Stages) (img obj : Image) (external : Exports) : Type where
  /-- [W] The `FullSsa` meaning of the program instruction selection reads. -/
  lowered : FullSsa.Program
  /-- [O] `P-LOWSEM-LINK` (C2): the lowered SSA program is in the domain of the full-form
  translation `CoreToFullSsa.programExt`. Removed by
  C2's `lower_rt` simulation PR together with `P-LOWSEM`. Consumed by `BackendSim`, which is
  indexed by `lowered`. -/
  lowLinks : CoreToFullSsa.programExt (loweredProgram st.optimized st.low) external = some lowered
  /-- [O] `P-LOWSEM` (C2): `lower_rt` refines the optimizer output resumably (`StageResumable`, a
  `ResumableHop` per valid entry; it subsumes the former `P-LOWSEM`, `LOW-BLOCK` and the
  `lower_rt` part of `RESUME-SCOPE`). Large item: C2's sub-tasks L1–L6 (one hop per `lower_rt`
  rewrite family, composed by `ResumableHop.trans`); blocked by D1 (Front C: `CoreToFullSsa`
  coverage). Consumed by proof (`OpenObligations.chain`). -/
  lowHop : StageResumable model.runtime external st.optimized (loweredProgram st.optimized st.low)
  -- GC (`Sim/SsaToMach/GCBridge.lean`, README "GC bridge premises"). The selection-side premises
  -- `P-B`, `P-B-SIM`, `P-RA-ROOTS`, `P-RA-LIVE`, `P-RA-CSR` are V2's single interface
  -- `SelectionRootsSound`; `covers_full_of_selection` turns it, `P-B2`, `P-RA-FRAME` and
  -- `P-RGC1` into `CoversFull` (proved: `BackendParts.gcCovered`).
  /-- [W] The per-function stack-map data the selector produced (`FunctionMaps`). -/
  fns : ssa.SsaFunction → Option SsaToMach.FunctionMaps
  /-- [W] At a `FullSsa` state, the function and safepoint index of each stopped frame. -/
  spAt : FullMachine.State World → Nat → Option (ssa.SsaFunction × Nat)
  /-- [W] At a `FullSsa` state, the machine location of each frame's SSA slot. -/
  place : FullMachine.State World → Nat → Nat → Option Spec.Mach.Loc
  /-- [W] At a `FullSsa` state, the physical return address of each stopped frame. -/
  frameRA : FullMachine.State World → Nat → Option Nat
  /-- [W] At a `FullSsa` state, the stack-map row the collector reads for each frame. -/
  frames : FullMachine.State World → List beamc_core.abi.StackMapEntry
  /-- [W] Return address of safepoint `j` of a function in the image, if it has a call. -/
  retAddr : ssa.SsaFunction → Nat → Option Nat
  /-- [W] Whether safepoint `j` of a function kept its stack-map row (`omit_safepoints`). -/
  retained : ssa.SsaFunction → Nat → Bool
  /-- [G] `P-FNS` (V2 with C2): the stack-map data is the pipeline's own — each `FunctionMaps`
  is a lowered function of `lower_program` (`P-LOWSEM`'s "the executed function is `low.ssa`")
  and the safepoint rows and frame size of the function `select_and_validate_with_external`
  produced from it. -/
  fnsPipeline : ∀ f fm, fns f = some fm → ∃ i : Nat, ∃ g : mach.PhysMachFunction, st.low.functions.val[i]? = some fm.low ∧
    fm.low.ssa = f ∧ st.mach.functions.val[i]? = some g ∧ fm.maps = g.safepoints ∧
    fm.frame = g.frame_size
  /-- [G] `SELECTION-ROOTS` (V2 `verify_selection`, `SelectionRootsSound`; it subsumes `P-B`,
  `P-B-SIM`, `P-RA-ROOTS`, `P-RA-LIVE` (location part) and `P-RA-CSR`): at every reachable state of
  the lowered program, each stopped frame is at a selected safepoint whose final row lists every
  live tagged value at its frame location. -/
  selectionRoots : ∀ s, ProgramReachable model.runtime lowered s →
    SsaToMach.SelectionRootsSound (loweredProgram st.optimized st.low) s fns (spAt s) (place s)
  /-- [G] `P-B2` (B2 `verify_encoded`: Rust V1.7a, Lean V1.9): the image's stack-map table holds
  the selected rows at the return addresses. -/
  encodedRows : ∀ f fm, fns f = some fm →
    SsaToMach.P_B2 img.stackMap (retAddr f) (retained f) fm.maps.val fm.frame.val
  /-- [G] `P-RA-FRAME` (V2 selection simulation, retained-ness with B2's table): a stopped frame's
  return address is its safepoint's, and that safepoint is retained. -/
  frameReturns : ∀ s, ProgramReachable model.runtime lowered s → ∀ d f i, spAt s d = some (f, i) →
    retained f i = true ∧ ∃ pc, frameRA s d = some pc ∧ retAddr f i = some pc
  /-- [G] `P-RGC1` (trusted runtime, `R-GC-1`, `walk_frame_views` `crates/beamrt/src/gc.rs`): the
  collector reads each frame's row at that frame's return address. Stated over the witness
  `frames`, so on its own it is easy to meet; tying `frames` to what the collector reads off a
  native state is part of `BACKEND-COMPOSE` until V2's `R-RT-*` contract moves it into
  `NativeModel`. -/
  collectorReads : ∀ s, ProgramReachable model.runtime lowered s → ∀ d pc, frameRA s d = some pc →
    (frames s)[d]? = img.stackMap pc
  /-- [W] Address in the image of op `k` of function `i`. -/
  opAddr : Nat → Nat → Nat
  /-- [G] `ENCODE` (B2 `verify_encoded` Lean soundness V1.9, opaque-instruction count to 0; the
  per-op ISA lemmas of Front B V1.x): the bytes at the address of every effect op (`EffectOp`)
  the selector produced implement it. No fragment predicate: an op whose `block` lemma does not
  exist yet keeps this open. Control, call, runtime and frame ops are part of `MachEv` (G1)
  inside `BACKEND-COMPOSE`; env-reading data ops (`EnvEffectOp`) are counted apart. -/
  encodedOps : ∀ i f k op, st.mach.functions.val[i]? = some f → f.ops.val[k]? = some op →
    EffectOp op → block img.text (opAddr i k) op
  /-- [G] `ENCODE-ENV` (Front B E5, `Sim/MachToIsa/VerifyEnv*.lean`): at the address of every
  env-reading data op (`EnvEffectOp`: `DivRem`, `FloatNeg`, `PrimDesc`, `LeaSym` of a literal) the
  image holds what `envBlock` says (`Top.x86EnvBlock` / `Top.a64EnvBlock`): the bytes implement the
  op under the target's `env` configuration, the primitive id field, or the literal relocation
  whose linking to `env.syms` is `TCB-LINK`. On x86-64, `LeaSym` of a function entry is carried by
  `X86EnvLayout.leaSymX` (`local_env_leaX`; `x86EnvBlock` asks nothing there). -/
  encodedEnvOps : ∀ i f k op, st.mach.functions.val[i]? = some f → f.ops.val[k]? = some op →
    EnvEffectOp op → envBlock st.mach img.text img.relocs (opAddr i k) op
  /-- [G] `REDS-SITE` (Front B / B2): every reduction-check site recorded in the image decodes as
  the check sequence at every native state reachable from a booted state, so the event semantics
  never blocks there. Consumed only through `BACKEND-COMPOSE` (its `progress` deliverable): the
  native semantics takes `redsSites` as given, and a wrong site would block the model instead of
  the machine. -/
  redsSites : ∀ call process native, model.boot obj call process native →
    ∀ trace reached, EventPath (NativeEdge isa reds model obj) native trace reached →
      ∀ c, obj.redsSites (reds.pc reached.cpu) = some c → ∃ taken t, reds.check reached.cpu c taken t

/-- What the GC premises give: at every reachable state of the lowered program, the rows the
collector reads cover every live tagged root (`CoversFull`), so a copying collection preserves
the program's values (`gc_preserves_full`). -/
def BackendParts.GcCovered {isa : Spec.Mach.LTS} {reds : RedsBackend isa.St}
    {model : NativeModel isa.St World}
    {block : List Std.U8 → Nat → beamc_core.mach.MachOp → Prop}
    {envBlock : BeamcCore.Mach.mach.PhysMachProgram → List Std.U8 → List BeamcProofs.Sim.Reloc → Nat → beamc_core.mach.MachOp → Prop} {st : Stages} {img obj : Image}
    {external : Exports}
    (parts : BackendParts isa reds model block envBlock st img obj external) : Prop :=
  ∀ s, ProgramReachable model.runtime parts.lowered s →
    SsaToMach.CoversFull (loweredProgram st.optimized st.low) s (parts.place s) (parts.frames s)

theorem BackendParts.gcCovered {isa : Spec.Mach.LTS} {reds : RedsBackend isa.St}
    {model : NativeModel isa.St World}
    {block : List Std.U8 → Nat → beamc_core.mach.MachOp → Prop}
    {envBlock : BeamcCore.Mach.mach.PhysMachProgram → List Std.U8 → List BeamcProofs.Sim.Reloc → Nat → beamc_core.mach.MachOp → Prop} {st : Stages} {img obj : Image}
    {external : Exports}
    (parts : BackendParts isa reds model block envBlock st img obj external) : parts.GcCovered :=
  fun s reachable => SsaToMach.covers_full_of_selection (parts.selectionRoots s reachable)
    parts.encodedRows (parts.frameReturns s reachable) (parts.collectorReads s reachable)

/-- **P-OBJ / driver**: the sections the production driver writes, as loaded, agree with the image
`compile_program` returns, which the encoder obligations are about. The production `beamc-driver` does not call
`compile_program`: it runs `pipeline.rs` (parallel per-function stages), the `v3_cache` and
`backend_cache` caches, and repacks stack maps, `pcln`, literals and boot tables in `obj_*`
(about 9k lines, not extracted). Removed by B2's `verify_object_tables` (V1.7d), which decodes
the final section bytes and compares them with the `compile_program` image. The caches are
outside the certified build (`SCOPE-NOCACHE`), so no cache-key argument is needed.

The loaded text is the image's text followed by padding (`img.text ++ pad`): the object writer pads
`.text` with nops to 64 bytes and records no unpadded length, so equality is false on every real
object (B2, #1145); for an executable `pad` also holds the driver's entry glue appended after the
core image (`DRIVER-ENTRY-GLUE`). The padding is left arbitrary: the ISA semantics read code only through
`X86BytesAt` / `fetch32`, which are stable under appending bytes (an instruction of `img.text`
decodes the same in `img.text ++ pad`; only a fetch that overlapped the end of `img.text`, which
found no instruction there, can find one in `img.text ++ pad`); a native run that reaches the padding is a run the
backend obligations must exclude or simulate either way. `redsSites` is not compared: it is the
model's annotation of where the event semantics sees a reduction check, not a section the loader
reads (the object stores no such table), so an equation with the image's sites would hold by
construction and check nothing. It is chosen with the proof, and `[G] redsSites` makes every
annotated site of `obj` a real check sequence on the loaded text. `entries` (and the atom table)
are compared, and an `obj` must take them from the written object, not copy the image's.
`relocs`: the image's relocations are the object's, in order, followed by relocations `extra`
that lie wholly in the padding (`img.text.length ≤ offset`): the driver's entry glue
(`DRIVER-ENTRY-GLUE`) calls the runtime through relocations of its own, so equality would be false
on every executable. The function table and `beamc_xret` (`funcs`, `xret`) are compared like the
entries. -/
def DriverAgrees (obj img : Image) : Prop :=
  (∃ pad, obj.text = img.text ++ pad) ∧ obj.stackMap = img.stackMap ∧ obj.entries = img.entries ∧
    obj.atoms = img.atoms ∧
    ∃ extra, obj.relocs = img.relocs ++ extra ∧ (∀ r ∈ extra, img.text.length ≤ r.offset.val) ∧
      obj.funcs = img.funcs ∧ obj.xret = img.xret

/-- What the backend composition has to deliver (fields tagged `[D]`, counted by
`top-obligations.sh` as deliverables of `BACKEND-COMPOSE`): from every booted native state, a
`NativeSimulation` of the final bytes into the **resumed** lowered program, related at the
lowered entry of the same call with nothing owed, given that the lowered program never gets stuck from there
(`SafeFrom`, which `ResumableHop.safe` derives from the source's safety); and native progress.
The simulation covers every native edge, so there is no vacuous group selection (gap G3), and
waiting for a message is matched by the source's re-polls. -/
structure BackendSim (isa : Spec.Mach.LTS) (reds : RedsBackend isa.St)
    (model : NativeModel isa.St World) (obj : Image) (lowered : FullSsa.Program) : Prop where
  /-- [D] The native simulation (V2 `verify_selection` on `MachEv` + Front B V1.6 `MachEv → ISA` +
  B2 encoding + the GC simulation), related at each booted entry, between the semantics with exit
  stack traces dropped (`SCOPE-STACKTRACE`, `Refine/Strip.lean`): beamrt captures the real frames,
  the lowered program records the raise operand. An exact simulation gives it
  (`NativeSimulation.strip`, `NativeSimulation.strip_related`). -/
  simulates : ∀ call process native, model.boot obj call process native → ∀ point,
    call.entry lowered = some point →
    SafeFrom (FullSsa.step model.runtime lowered) (State.initial point process call.args) →
    ∃ sim : NativeSimulation (stripEdge (NativeEdge isa reds model obj)) (EventFinal model.abi.strip)
        (resumeStep (stripStep (FullSsa.step model.runtime lowered))),
      sim.related native (State.initial point process call.args) []
  /-- [D] Native progress: a reachable native state takes a step, ends, or is a fail-stop state
  of the runtime (`EventABI.failStopAt`: the instance ends there), so the final bytes never fall
  off the modelled semantics (undecodable bytes, a jump out of the code, a runtime boundary the
  ABI model does not cover). Owed, as `simulates`, only from an entry of `lowered` the lowered
  program is safe from (what `ResumableHop.safe` gives the composition). -/
  progress : ∀ call process native, model.boot obj call process native → ∀ point,
    call.entry lowered = some point →
    SafeFrom (FullSsa.step model.runtime lowered) (State.initial point process call.args) →
    ∀ trace reached, EventPath (NativeEdge isa reds model obj) native trace reached →
      (∃ events next, NativeEdge isa reds model obj reached events next) ∨
        (∃ last final, EventFinal model.abi reached last final) ∨ model.abi.failStopAt reached.cpu

/-! ## The optimizer -/

/-- The optimizer hop, stage by stage along the extracted execution
(`OptimizerPrefix.Execution`, `Opt/Extracted/OptimizerPrefixExecution.lean:13`), for every
execution of the actual invocation. Each field is the refinement of one stage's real output, not
the "changed nothing" restriction of the default chain (`OptimizerPrefix.StaticInput`, which is
false for most real compiles; see `OptimizerStaticRoute`).

Per pass, the docstrings say which kind of obligation remains:
(i) the pass has a changed-output proof; what is open is the `VerifiedFacts` / `verify_code`
source of its input (K2 table rows);
(ii) the pass has no unconditional changed-output proof; what is open is the soundness of the
Route B SSA→SSA validator on that stage (`validate input output = ok → output refines input`,
shape to be aligned with Front K's 06:00 specification);
(c) proved but not wired into the default stage. -/
structure OptimizerParts (runtime : Runtime World) (p q : ssa.SsaProgram)
    (plan : witness.ProgramWitness) (external : Exports) : Prop where
  /-- [O] `OPT-FOLD-STAGE` (Front K2 / Front K): `opt_begin`, `opt_fold` and its cleanup.
  (i) fold_function, prune, merge, dce: input facts, K2 rows 1–4. (ii) schedule (Route B, or
  Route C milestone 0: the `swap` lemma). -/
  foldStage : ∀ {stats}, opt.optimize_program_with_stats p plan = ok (.Ok (q, stats)) →
    ∀ execution : OptimizerPrefix.Execution p plan q stats,
      StageResumable runtime external p execution.foldChecked.p
  /-- [O] `OPT-INLINE-STAGE`: `opt_inline_tco`. (i) tco, bsm hoist: K2 rows 5–6. (ii) inline
  (Route B v2: callee unfolding). -/
  inlineStage : ∀ {stats}, opt.optimize_program_with_stats p plan = ok (.Ok (q, stats)) →
    ∀ execution : OptimizerPrefix.Execution p plan q stats,
      StageResumable runtime external execution.foldChecked.p execution.inlineChecked.p
  /-- [O] `OPT-SROA-STAGE`: `opt_sroa_dualabi`. (i) sroa: K2 row 7. (ii) dual_abi, redirect_all
  (Route B v2: ABI contract, wrapper unfolding). -/
  sroaStage : ∀ {stats}, opt.optimize_program_with_stats p plan = ok (.Ok (q, stats)) →
    ∀ execution : OptimizerPrefix.Execution p plan q stats,
      StageResumable runtime external execution.inlineChecked.p execution.specializationChecked.p
  /-- [O] `OPT-ROUNDS-FINISH-STAGE`: the scalar rounds and `opt_finish`. (i) scalar fold, unbox,
  peephole, gvn, licm, sink: K2 rows 8–14. (ii) spec_loops (Route B v1), spec_return (Route B v3:
  function contracts), remat (Route B v0), unroll (Route B v1). (c) forward
  (`ForwardAlias.forward_sound`, recorded finish mode only). -/
  finishStage : ∀ {stats}, opt.optimize_program_with_stats p plan = ok (.Ok (q, stats)) →
    ∀ execution : OptimizerPrefix.Execution p plan q stats,
      StageResumable runtime external execution.prepared.p q

/-! ## All open obligations of one compilation -/

/-- Every step from the decoded modules to the final bytes that is not proved on `main`. Each hop
is one instance of the resumable refinement interface (`Top/Resumable.lean`): lift and the
optimizer / `lower_rt` stages a `ResumableHop`, the backend a `NativeSimulation`. `mode` is the
build mode of the compilation (`CompileSpec`); the optimizer fields are owed only where that mode
runs the optimizer. -/
structure OpenObligations (isa : Spec.Mach.LTS) (reds : RedsBackend isa.St)
    (model : NativeModel isa.St World)
    (block : List Std.U8 → Nat → beamc_core.mach.MachOp → Prop)
    (envBlock : BeamcCore.Mach.mach.PhysMachProgram → List Std.U8 → List BeamcProofs.Sim.Reloc → Nat → beamc_core.mach.MachOp → Prop) (mode : Std.U64)
    (st : Stages) (plan : witness.ProgramWitness) (img obj : Image) : Type where
  -- Front end and lifter (Front C, lifter line)
  /-- [O] `DECODE-LIT-TOTAL` (E1): every literal of every module converts to a value. A
  non-vacuity obligation: the proof does not use it, but a literal that converts to `none` is a
  source operand the program gets stuck on, so `SafeFrom` fails and the theorem says nothing about
  that program. The decoder itself accepts every table (`CompileSpec.literals_decode`, formerly
  `DECODE-LIT`); `Frontend.etfValue` still gives `none` for an atom missing from `link.names`, a
  native record with flags > 1, and a map whose key and value counts differ. Close by showing
  that the production decoder rejects these, or by moving them to `SCOPE-FRAGMENT`. -/
  literalsTotal : ∀ m ∈ st.beam.modules.val, ∀ values,
    Frontend.literalValues model.link m.literals.val = ok values → ∀ v ∈ values, v.isSome
  /-- [O] `DECODE-PROJ` (E1): the reference front end accepts every module **inside the modelled
  fragment** (`Fragment.InFragment`, one field per `SCOPE-FRAGMENT` row), so the source program
  exists. What remains here is the totality of `projectModules` on that fragment; the fragment
  itself is a premise of the top theorems (`inFragment`). -/
  sourceProjects : ∀ plan, BeamcCore.Lift.ssa.program.lift_prepare st.beam = ok (.Ok plan) →
    (∀ i m, st.beam.modules.val[i]? = some m →
      Fragment.InFragment model.link m (moduleLiterals model.link st.beam.modules.val i)) →
    ∃ raw names, LiftSourceNames.projectModules model.link plan
      (moduleLiterals model.link st.beam.modules.val) = some (raw, names)
  /-- [O] `BOOT-EXPORT` (Front C / loader model): every entry the loader can start is an export of
  the source program. -/
  bootExported : ∀ source, SourceProgramOf model.link st.beam source →
    ∀ call process native, model.boot obj call process native →
      ∃ start, SourceBoot source call process start
  /-- [O] `BOOT-ENTRY` (E1, with the encoder's export table): the converse of `BOOT-EXPORT`:
  every export of the source program has an entry in the loaded image's export table, so the
  conclusion is not vacuous by an empty table (`ExportBoot` starts only at its entries). -/
  exportsEntered : ∀ source, SourceProgramOf model.link st.beam source →
    ∀ call (process : Process World) (start : State World), SourceBoot source call process start →
      ∃ entry, obj.entries call.modAtom call.funAtom call.args.length = some entry
  -- The imports every stage below links against are the runtime's builtins, `linkExternal
  -- model.link`; they name no function of the program (`linkExternal_outside`, F0 row 6, which
  -- discharges the former `EXT-OUTSIDE`).
  /-- [W] The linked lifted program. -/
  lifted : LiftSsaExt.Program
  /-- [O] `LIFT-LINK` (lifter line): the lifter's output links. -/
  liftLinks : LiftSsaExt.program st.core (linkExternal model.link) = some lifted
  /-- [W] The linked entry state of each booted call. -/
  linkedStart : ExportedCall → Process World → State World
  /-- [O] `LIFT-HOP` (lifter line / Front C): from each booted entry, the lifted program refines the
  BEAM source resumably — a `ResumableHop` from the linked entry to the source entry. It subsumes
  the former `LIFT-AGREE`, `LIFT-COVER`, `LIFT-DIVERGE`, `LIFT-BLOCK`, `LIFT-REPR` and the lift
  part of `RESUME-SCOPE`. Large item: Front C to supply the sub-tasks (a backward simulation built
  from the checked lifter sites of `LiftReverse.Coverage`, with the resumed states of
  `StopSite.blocked` related). Owed only when the source is safe from that entry (`SafeHop`):
  where BEAM behavior is undefined the lifted program may do anything. -/
  liftHop : ∀ plan raw names, BeamcCore.Lift.ssa.program.lift_prepare st.beam = ok (.Ok plan) →
    LiftSourceNames.projectModules model.link plan (moduleLiterals model.link st.beam.modules.val) =
      some (raw, names) →
    ∀ call process native start, model.boot obj call process native →
      SourceBoot (LiftSourceNames.canonicalModules names raw) call process start →
      SafeHop (FullSsa.step model.runtime (LiftVertical.project lifted))
        (LiftGuard.sourceStep model.runtime (LiftSourceNames.canonicalModules names raw))
        (linkedStart call process) start
  -- Optimizer (Front K / K2). The stages compose by proof: `OptimizerParts.refines`.
  /-- [W] The `FullSsa` meaning of the lifter output. -/
  input : FullSsa.Program
  /-- [O] `OPT-IN-LINK` (Front K / lifter line): the lifter output is in the domain of the
  full-form translation `CoreToFullSsa.programExt`. -/
  inputLinks : CoreToFullSsa.programExt st.core (linkExternal model.link) = some input
  /-- [O] `LIFT-PROJECT` (Front C, part of L1): the lifter's rows, projected to `FullSsa`, are
  the full-form translation of the lifter output (`project lifted = input`, i.e.
  `programExt = project ∘ LiftSsaExt.program`). Inside the domain of the reference translation
  `CoreToFullSsa.program` it follows from `LiftVertical.linked_project_eq` and
  `CoreToFullSsa.programExt_of_program` (`liftProject_of_program`), so programs such as F0 owe
  nothing here; a program with extended rows (any `func_info` fail block, select, handler or
  receive) needs the L1 equivalence. Weight 1 pending Front C's split of L1. -/
  liftProject : LiftVertical.project lifted = input
  -- The lifter output's atom table agrees with the runtime's (`FullSsa.Program.RuntimeLinked`):
  -- `runtimeLinked_of_interned` from the premises `LinkAgrees` and `InternedAtomsAgree` (F0 row 10,
  -- which discharges the former `OPT-RTLINK`).
  /-- [O] `OPT-ENTRY` (Front K / loader model): a booted call is a valid exported call of the
  lifter output, and the linked entry state is the initial state at that entry. -/
  entries : ∀ call process native, model.boot obj call process native →
    ∃ s, call.ValidFor input ∧ call.entry input = some s ∧
      linkedStart call process = State.initial s process call.args
  /-- [S] The optimizer stages of the actual invocation, owed only in a build mode that runs the
  optimizer: the certified build (`certified mode`) hands the lifter output to `lower_rt`
  unchanged (`OptimizeStep`), and the optimizer hop is the identity there
  (`StageResumable.refl inputLinks`, in `OpenObligations.chain`). -/
  optimizer : certified mode = false → OptimizerParts model.runtime st.core st.optimized plan
    (linkExternal model.link)
  -- Backend: lower_rt, instruction selection, GC, encoding (C2, V2, Front B, B2)
  /-- [S] The backend pieces stated on the actual `lower_rt` / `mach` outputs and image. -/
  backend : BackendParts isa reds model block envBlock st img obj (linkExternal model.link)
  /-- [O] `BACKEND-COMPOSE` (nobody yet; proposed V2 with Front B V1.6 and C2): the backend pieces
  compose into a native simulation of the final bytes. This is where the premises that cannot be
  stated on `main` live: the value part of `P-RA-LIVE` and `P-REPR` (`SafepointRelFull`: the root
  locations hold the current values, `FullVal` ↦ heap words, V2 gap G2), `P-SPREL`, `P-OPND`
  (operands of a safepoint call are not roots), the Mach event semantics `MachEv` (G1) with the
  ISA meaning of control, call and runtime ops, relating the witnesses `spAt` / `place` / `frames`
  to native states, and the use of `gc_preserves_full` (C2) with the coverage it is handed
  (`GcCovered`, proved from the GC fields by `covers_full_of_selection`). -/
  compose : backend.GcCovered → DriverAgrees obj img → model.Coherent →
    BackendSim isa reds model obj backend.lowered

/-- The stages chain into one resumable refinement of the optimizer's input by its output. -/
theorem OptimizerParts.refines {runtime : Runtime World} {p q : ssa.SsaProgram}
    {plan : witness.ProgramWitness} {external : Exports}
    (parts : OptimizerParts runtime p q plan external)
    (ran : opt.optimize_program p plan = ok (.Ok q)) : StageResumable runtime external p q := by
  unfold opt.optimize_program at ran
  obtain ⟨result, withStats, matched⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp ran
  cases result with
  | Err error => cases ok_injective matched
  | Ok pair =>
    obtain ⟨output, stats⟩ := pair
    cases ok_injective matched
    obtain ⟨execution⟩ := OptimizerPrefix.execution_of_run withStats
    have prepare : StageResumable runtime external execution.specializationChecked.p
        execution.prepared.p := by
      -- the prepare rounds and the checkpoint leave the program unchanged, and `sroaStage`
      -- already lowers it: the stage is the identity (`StageResumable.refl`)
      obtain ⟨_, _, _, lowered, _⟩ := parts.sroaStage withStats execution
      rw [execution.prepared_program,
        ← Pipeline.checkpoint_preserves_program execution.specializeCheck]
      exact StageResumable.refl lowered
    exact (((parts.foldStage withStats execution).trans (parts.inlineStage withStats execution)).trans
      ((parts.sroaStage withStats execution).trans prepare)).trans
      (parts.finishStage withStats execution)

/-- `LIFT-PROJECT` inside the domain of the reference translation: there the lifter took its
reference rows, and `programExt` agrees with `program`. -/
theorem liftProject_of_program {core : ssa.SsaProgram} {external : Exports}
    {lifted : LiftSsaExt.Program} {standard input : FullSsa.Program}
    (linked : LiftSsaExt.program core external = some lifted)
    (accepted : CoreToFullSsa.program core external = some standard)
    (full : CoreToFullSsa.programExt core external = some input) :
    LiftVertical.project lifted = input := by
  rw [(LiftVertical.linked_project_eq linked accepted).2]
  exact Option.some.inj ((CoreToFullSsa.programExt_of_program accepted).symm.trans full)

/-- **The chain below the lift** (proved): from each booted entry, the program `lower_rt` hands to
instruction selection refines the lifted program resumably, from its entry of the same call to the
linked entry. In the certified build the optimizer hop is the identity; otherwise it is the chain
of the optimizer stages (`OptimizerParts.refines`). -/
theorem OpenObligations.chain {isa : Spec.Mach.LTS} {reds : RedsBackend isa.St}
    {model : NativeModel isa.St World}
    {block : List Std.U8 → Nat → beamc_core.mach.MachOp → Prop}
    {envBlock : BeamcCore.Mach.mach.PhysMachProgram → List Std.U8 → List BeamcProofs.Sim.Reloc → Nat → beamc_core.mach.MachOp → Prop} {mode : Std.U64} {st : Stages}
    {plan : witness.ProgramWitness} {img obj : Image}
    (obligations : OpenObligations isa reds model block envBlock mode st plan img obj)
    (ran : OptimizeStep mode plan st.core st.optimized)
    (interned : model.InternedAtomsAgree) (names : model.link.names = st.core.atom_table.val)
    {call : ExportedCall} {process : Process World} {native : EventState isa.St World}
    (booted : model.boot obj call process native) :
    ∃ point, call.entry obligations.backend.lowered = some point ∧
      SafeHop (FullSsa.step model.runtime obligations.backend.lowered)
        (FullSsa.step model.runtime (LiftVertical.project obligations.lifted))
        (State.initial point process call.args) (obligations.linkedStart call process) := by
  obtain ⟨s, valid, hs, linked⟩ := obligations.entries call process native booted
  have optimizerHop : StageResumable model.runtime (linkExternal model.link) st.core st.optimized := by
    unfold OptimizeStep at ran
    by_cases bypass : certified mode = true
    · rw [if_pos bypass] at ran
      rw [ran.2]
      exact StageResumable.refl obligations.inputLinks
    · rw [if_neg bypass] at ran
      exact (obligations.optimizer (by simpa using bypass)).refines ran
  obtain ⟨A, C, ha, hc, atoms, signatures, exported, hop⟩ :=
    optimizerHop.trans obligations.backend.lowHop
  obtain rfl := Option.some.inj (ha.symm.trans obligations.inputLinks)
  obtain rfl := Option.some.inj (hc.symm.trans obligations.backend.lowLinks)
  have present : (call.entry obligations.backend.lowered).isSome := by rw [exported call, hs]; rfl
  obtain ⟨point, hp⟩ := Option.isSome_iff_exists.mp present
  have chain := hop call process s point
    (runtimeLinked_of_interned interned names obligations.inputLinks) valid hs hp
  rw [← obligations.liftProject, ← linked] at chain
  exact ⟨point, hp, chain⟩

/-! ## From the driver's output to one compilation -/

/-- The obligations of one driver run `driver raw target witness = some obj`: the unextracted
production functions decompose as the Rust code says, and every compilation they denote meets
`OpenObligations`. -/
structure EndToEndObligations (isa : Spec.Mach.LTS) (reds : RedsBackend isa.St)
    (model : NativeModel isa.St World)
    (block : List Std.U8 → Nat → beamc_core.mach.MachOp → Prop)
    (envBlock : BeamcCore.Mach.mach.PhysMachProgram → List Std.U8 → List BeamcProofs.Sim.Reloc → Nat → beamc_core.mach.MachOp → Prop) (prod : Production)
    (raw : List (Slice Std.U8)) (target : Target) (witness : witness.ProgramWitness)
    (obj : Image) : Type where
  /-- [O] `DRIVER` (B2 V1.7d `verify_object_tables`): what the driver wrote is
  what the orchestration returns in the certified build mode on the driver's module order
  (`DriverAgrees`, which also covers `P-OBJ`). -/
  driver : prod.driver raw target witness = some obj →
    ∃ img, prod.compileProgram certifiedMode (prod.canonicalOrder raw) target witness = some img ∧
      DriverAgrees obj img
  /-- [S] The open obligations of the compilation the driver run denotes, on the runtime linkage
  the top theorems assume (`linkTable`: the runtime's atom names are the compiler's atom table).
  Without it the front-end fields (`literalsTotal`, `sourceProjects`) are false for an arbitrary
  `model.link`, so no general lemma could provide them. -/
  compilation : ∀ st img, (∃ (eR : prod.Ends) (extra : alloc.vec.Vec ssa.FuncId) (e1 : prod.Ends),
      CompileSpec certifiedMode (prod.canonicalOrder raw) target witness
        (alloc.vec.Vec.deref extra) st ∧
      prod.ends.extra_external eR st.low = ok extra ∧
      prod.Finished certifiedMode eR st.mach target img e1) →
    DriverAgrees obj img → model.link.names = st.core.atom_table.val →
    OpenObligations isa reds model block envBlock certifiedMode st witness img obj

end BeamcProofs.Top
