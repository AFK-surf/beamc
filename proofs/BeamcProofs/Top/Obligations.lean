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
import BeamcProofs.Top.FunIndexDef

namespace BeamcProofs.Top

open Aeneas Aeneas.Std Result
open BeamcCore.Opt BeamcCore.Mach BeamcCore.LowerRt
open BeamcProofs.Spec FullMachine
open BeamcProofs.Sim
open BeamcProofs.Sim.BeamToSsa
open BeamcProofs.Sim.EndToEnd
open BeamcProofs.Opt.FullPassSound (ExportedCall ProgramPipelineSound ProgramReachable InfiniteRun
  VisiblePrefix InfiniteTraceRefinesAt eraseInternalEvents)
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

/-- The `lower_rt` piece of the SSA → Mach → bytes hop: the lowered program in `FullSsa` and its
refinement of the optimizer output. The selection / GC / encoding correctness of the certified
(narrow) build is carried by the two hops `BackendSim` composes (`nativeMachEv_all`, from the
certified run, and `machSim_run`), so no per-field selection, GC or encoding obligation is stated
here (lead's ruling 12-14 00:32, R11: nothing the production route does not use; a widening that
needs them states them with its own theorem). `block` is kept as the parameter `OpenObligations`
and the stage interfaces carry. -/
structure BackendParts (isa : Spec.Mach.LTS) (reds : RedsBackend isa.St)
    (model : NativeModel isa.St World) (block : List Std.U8 → Nat → beamc_core.mach.MachOp → Prop)
    (st : Stages) (img obj : Image) (external : Exports) : Type where
  /-- [W] The `FullSsa` meaning of the program instruction selection reads. -/
  lowered : FullSsa.Program
  /-- [O] `P-LOWSEM-LINK` (C2): the lowered SSA program is in the domain of the full-form
  translation `CoreToFullSsa.programExt`. Removed by
  C2's `lower_rt` simulation PR together with `P-LOWSEM`. Consumed by `BackendSim`, which is
  indexed by `lowered`. -/
  lowLinks : CoreToFullSsa.programExt (loweredProgram st.optimized st.low) external (some st.funIndex) =
    some lowered
  /-- [O] `P-LOWSEM` (C2): `lower_rt` refines the optimizer output resumably (`StageResumable`, a
  `ResumableHop` per valid entry; it subsumes the former `P-LOWSEM`, `LOW-BLOCK` and the
  `lower_rt` part of `RESUME-SCOPE`). Large item: C2's sub-tasks L1–L6 (one hop per `lower_rt`
  rewrite family, composed by `ResumableHop.trans`); blocked by D1 (Front C: `CoreToFullSsa`
  coverage). Consumed by proof (`OpenObligations.chain`). -/
  lowHop : StageResumable model.runtime external (some st.funIndex) st.optimized
    (loweredProgram st.optimized st.low)

/-- **The object's literal data agrees with the image's** (`DriverAgrees`' literal clause, under
`META-DRIVER`: the certified driver runs the object literal check on the bytes it writes,
`objlits::verify_object_literals` after `write_object_with`, fail closed). Either the object's literal
view and data symbols are the image's (the driver that returns the image, `checkedDriver`), or the
object's literal view `vo`, whose data symbols the object's are, passed `objlits.check` against the
image view's snapshot (`LIT-SYMS-POST-GLUE`, #1966 / #1975): the decoded literal areas are the
image's, every literal symbol the object keeps is at the image's place relative to
`beamc_pure_literals`, every literal reference resolves inside the object. The driver prunes
unreferenced literal symbols, so the two symbol sets need not be equal. -/
def LitAgrees (obj img : Image) : Prop :=
  (obj.litProg = img.litProg ∧ obj.dataSyms = img.dataSyms) ∨
  ∃ vo vi snap outside, obj.litProg = some vo ∧ img.litProg = some vi ∧
    obj.dataSyms = (Image.ofProgram vo).dataSyms ∧
    BeamcCore.Verify.encode.verify.objlits.snapshot vi = .ok (.Ok snap) ∧
    BeamcCore.Verify.encode.verify.objlits.check snap vo outside = .ok (.Ok ())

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
backend obligations must exclude or simulate either way. `redsSites`: the object stores no such
table, so the loaded object's reduction-check sites are not a section the loader reads but the
native semantics' annotation of the loaded text; the driver model fixes it to the compiler's
validated annotation (`obj.redsSites = img.redsSites`, `img.redsSites` the `reds_sites` table
`Image.ofProgram` reads; META-DRIVER, a ghost field, no runtime trust; REDS-SITES-SOURCE (b)), the
same for every program. Before, it was chosen with the proof, and `[G] redsSites` makes every
annotated site of `obj` a real check sequence on the loaded text. `entries` (and the atom table)
are compared, and an `obj` must take them from the written object, not copy the image's.
`relocs`: the image's relocations are the object's, in order, followed by relocations `extra`
that lie wholly in the padding (`img.text.length ≤ offset`): the driver's entry glue
(`DRIVER-ENTRY-GLUE`) calls the runtime through relocations of its own, so equality would be false
on every executable. The function table and `beamc_xret` (`funcs`, `xret`) are compared like the
entries, and so is the local fun signature table (`funs`, `IMAGE-DATA`: the rows the loader reads, which
`Image.ofProgram` reads as `programFuns`). The linked local fun rows with their FunT indices
(`localFuns`, FUNINDEX-OF-IMAGE: `((xentry, num_free, mod_atom), new_index)` of each 28-byte
`LocalFunEntry`, which `Image.funIndexOf` and so `ProgOfImage.funIndexAt` read) are compared too:
one more fact the driver is trusted with (`META-DRIVER`, #1823): it leaves those rows as
`finish_checked` linked them, and the certified object-table check does not decode them. The
literal data agrees as `LitAgrees` says. -/
def DriverAgrees (obj img : Image) : Prop :=
  (∃ pad, obj.text = img.text ++ pad) ∧ obj.stackMap = img.stackMap ∧ obj.entries = img.entries ∧
    obj.atoms = img.atoms ∧
    ∃ extra, obj.relocs = img.relocs ++ extra ∧ (∀ r ∈ extra, img.text.length ≤ r.offset.val) ∧
      obj.funcs = img.funcs ∧ obj.xret = img.xret ∧ obj.redsSites = img.redsSites ∧ obj.funs = img.funs ∧
      obj.localFuns = img.localFuns ∧ LitAgrees obj img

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
        (∃ last final, EventFinal model.abi reached last final) ∨ model.abi.failStopAt reached.cpu ∨
          ∃ e, model.abi.envEndAt reached.cpu reached.world e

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
    (plan : witness.ProgramWitness) (external : Exports)
    (funIndex : Option CoreToFullSsa.FunIndexTable) : Prop where
  /-- [O] `OPT-FOLD-STAGE` (Front K2 / Front K): `opt_begin`, `opt_fold` and its cleanup.
  (i) fold_function, prune, merge, dce: input facts, K2 rows 1–4. (ii) schedule (Route B, or
  Route C milestone 0: the `swap` lemma). -/
  foldStage : ∀ {stats}, opt.optimize_program_with_stats p plan = ok (.Ok (q, stats)) →
    ∀ execution : OptimizerPrefix.Execution p plan q stats,
      StageResumable runtime external funIndex p execution.foldChecked.p
  /-- [O] `OPT-INLINE-STAGE`: `opt_inline_tco`. (i) tco, bsm hoist: K2 rows 5–6. (ii) inline
  (Route B v2: callee unfolding). -/
  inlineStage : ∀ {stats}, opt.optimize_program_with_stats p plan = ok (.Ok (q, stats)) →
    ∀ execution : OptimizerPrefix.Execution p plan q stats,
      StageResumable runtime external funIndex execution.foldChecked.p execution.inlineChecked.p
  /-- [O] `OPT-SROA-STAGE`: `opt_sroa_dualabi`. (i) sroa: K2 row 7. (ii) dual_abi, redirect_all
  (Route B v2: ABI contract, wrapper unfolding). -/
  sroaStage : ∀ {stats}, opt.optimize_program_with_stats p plan = ok (.Ok (q, stats)) →
    ∀ execution : OptimizerPrefix.Execution p plan q stats,
      StageResumable runtime external funIndex execution.inlineChecked.p
        execution.specializationChecked.p
  /-- [O] `OPT-ROUNDS-FINISH-STAGE`: the scalar rounds and `opt_finish`. (i) scalar fold, unbox,
  peephole, gvn, licm, sink: K2 rows 8–14. (ii) spec_loops (Route B v1), spec_return (Route B v3:
  function contracts), remat (Route B v0), unroll (Route B v1). (c) forward
  (`ForwardAlias.forward_sound`, recorded finish mode only). -/
  finishStage : ∀ {stats}, opt.optimize_program_with_stats p plan = ok (.Ok (q, stats)) →
    ∀ execution : OptimizerPrefix.Execution p plan q stats,
      StageResumable runtime external funIndex execution.prepared.p q

/-! ## All open obligations of one compilation -/

/-- Every step from the decoded modules to the final bytes that is not proved on `main`. Each hop
is one instance of the resumable refinement interface (`Top/Resumable.lean`): lift and the
optimizer / `lower_rt` stages a `ResumableHop`, the backend a `NativeSimulation`. `mode` is the
build mode of the compilation (`CompileSpec`); the optimizer fields are owed only where that mode
runs the optimizer. -/
structure OpenObligations (isa : Spec.Mach.LTS) (reds : RedsBackend isa.St)
    (model : NativeModel isa.St World)
    (block : List Std.U8 → Nat → beamc_core.mach.MachOp → Prop) (mode : Std.U64)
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
  liftLinks : LiftSsaExt.program st.core (linkExternal model.link) (some st.funIndex) = some lifted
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
  inputLinks : CoreToFullSsa.programExt st.core (linkExternal model.link) (some st.funIndex) = some input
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
    (linkExternal model.link) (some st.funIndex)
  -- Backend: lower_rt, instruction selection, GC, encoding (C2, V2, Front B, B2)
  /-- [S] The backend pieces stated on the actual `lower_rt` / `mach` outputs and image. -/
  backend : BackendParts isa reds model block st img obj (linkExternal model.link)
  /-- [O] `BACKEND-COMPOSE` (nobody yet; proposed V2 with Front B V1.6 and C2): the backend pieces
  compose into a native simulation of the final bytes. This is where the premises that cannot be
  stated on `main` live: the value part of `P-RA-LIVE` and `P-REPR` (`SafepointRelFull`: the root
  locations hold the current values, `FullVal` ↦ heap words, V2 gap G2), `P-SPREL`, `P-OPND`
  (operands of a safepoint call are not roots), the Mach event semantics `MachEv` (G1) with the
  ISA meaning of control, call and runtime ops, relating the witnesses `spAt` / `place` / `frames`
  to native states, and the use of `gc_preserves_full` (C2) with the coverage it is handed
  -/
  compose : DriverAgrees obj img → model.Coherent →
    BackendSim isa reds model obj backend.lowered

/-- The stages chain into one resumable refinement of the optimizer's input by its output. -/
theorem OptimizerParts.refines {runtime : Runtime World} {p q : ssa.SsaProgram}
    {plan : witness.ProgramWitness} {external : Exports}
    {funIndex : Option CoreToFullSsa.FunIndexTable}
    (parts : OptimizerParts runtime p q plan external funIndex)
    (ran : opt.optimize_program p plan = ok (.Ok q)) : StageResumable runtime external funIndex p q := by
  unfold opt.optimize_program at ran
  obtain ⟨result, withStats, matched⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp ran
  cases result with
  | Err error => cases ok_injective matched
  | Ok pair =>
    obtain ⟨output, stats⟩ := pair
    cases ok_injective matched
    obtain ⟨execution⟩ := OptimizerPrefix.execution_of_run withStats
    have prepare : StageResumable runtime external funIndex execution.specializationChecked.p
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
    (linked : LiftSsaExt.program (funIndex := none) core external = some lifted)
    (accepted : CoreToFullSsa.program (funIndex := none) core external = some standard)
    (full : CoreToFullSsa.programExt (funIndex := none) core external = some input) :
    LiftVertical.project lifted = input := by
  rw [(LiftVertical.linked_project_eq linked accepted).2]
  exact Option.some.inj ((CoreToFullSsa.programExt_of_program accepted).symm.trans full)

/-- **The chain below the lift** (proved): from each booted entry, the program `lower_rt` hands to
instruction selection refines the lifted program resumably, from its entry of the same call to the
linked entry. In the certified build the optimizer hop is the identity; otherwise it is the chain
of the optimizer stages (`OptimizerParts.refines`). -/
theorem OpenObligations.chain {isa : Spec.Mach.LTS} {reds : RedsBackend isa.St}
    {model : NativeModel isa.St World}
    {block : List Std.U8 → Nat → beamc_core.mach.MachOp → Prop} {mode : Std.U64} {st : Stages}
    {plan : witness.ProgramWitness} {img obj : Image}
    (obligations : OpenObligations isa reds model block mode st plan img obj)
    (ran : OptimizeStep mode plan st.core st.optimized)
    (interned : model.InternedAtomsAgree) (names : model.link.names = st.core.atom_table.val)
    {call : ExportedCall} {process : Process World} {native : EventState isa.St World}
    (booted : model.boot obj call process native) :
    ∃ point, call.entry obligations.backend.lowered = some point ∧
      SafeHop (FullSsa.step model.runtime obligations.backend.lowered)
        (FullSsa.step model.runtime (LiftVertical.project obligations.lifted))
        (State.initial point process call.args) (obligations.linkedStart call process) := by
  obtain ⟨s, valid, hs, linked⟩ := obligations.entries call process native booted
  have optimizerHop : StageResumable model.runtime (linkExternal model.link) (some st.funIndex)
      st.core st.optimized := by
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
    (block : List Std.U8 → Nat → beamc_core.mach.MachOp → Prop) (prod : Production)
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
      prod.Finished certifiedMode eR st.beam st.mach target img e1) →
    DriverAgrees obj img → model.link.names = st.core.atom_table.val →
    OpenObligations isa reds model block certifiedMode st witness img obj

end BeamcProofs.Top
