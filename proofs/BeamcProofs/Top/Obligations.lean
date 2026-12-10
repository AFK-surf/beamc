/-
Everything the top-level theorem (`BeamcProofs/Top.lean`) still assumes, one named field per
open step. The proof of the theorem only composes these fields with proved theorems.

Field docstrings start with a tag that `proofs/scripts/top-obligations.sh` counts:
* `[O]` an obligation: a proposition nobody has proved yet, with its owner and the PR or
  checker expected to remove it;
* `[W]` a witness: data chosen by whoever discharges the obligations (placements, linked
  programs, per-function tables). Witnesses are not assumptions;
* `[G]` a sub-goal: a proposition consumed only as an input of a composition obligation
  (`BACKEND-COMPOSE`). Proving it does not lower what remains, so the census lists it apart;
* `[S]` a sub-structure, `[D]` a deliverable of `BACKEND-COMPOSE`.

Obligations are per compilation: a translation validator run by the compiler discharges such a
field for every program it accepts once its soundness theorem is proved.
-/
import BeamcProofs.Top.Pipeline
import BeamcProofs.Sim.SsaToMach.GCBridge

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

/-- Blocking is preserved: a run of `target` that blocks after emitting `events` is matched by a
run of `source` that blocks after the same language-level events. -/
def BlockRefinesAt {S : Type} (target source : S → TracedStep S) (targetStart sourceStart : S) : Prop :=
  ∀ events, BlocksAfter target targetStart events →
    ∃ origin, BlocksAfter source sourceStart origin ∧ eraseRuntimeEvents origin = eraseRuntimeEvents events

theorem BlockRefinesAt.trans {S : Type} {a b c : S → TracedStep S} {sa sb sc : S}
    (ab : BlockRefinesAt a b sa sb) (bc : BlockRefinesAt b c sb sc) : BlockRefinesAt a c sa sc := by
  unfold BlockRefinesAt at *
  intro events blocked
  obtain ⟨mid, midBlocked, midSame⟩ := ab events blocked
  obtain ⟨origin, originBlocked, originSame⟩ := bc mid midBlocked
  exact ⟨origin, originBlocked, originSame.trans midSame⟩

/-- Divergence is matched: an infinite run of `target` corresponds to an infinite or blocking run
of `source` (`DivergeMatch`). -/
def DivergeRefinesAt {S : Type} (target source : S → TracedStep S) (targetStart sourceStart : S) : Prop :=
  ∀ states events, InfiniteRun target targetStart states events → DivergeMatch source sourceStart events


/-- The pieces of the SSA → Mach → bytes hop that can be stated today on the extracted
`lower_rt` / `mach` outputs and the encoder's image. `block code pc op` says the bytes at `pc`
implement the straight-line effect of `op` (`BlockX86` / `BlockA64` of `effOp op`); its
coverage grows with the per-op ISA lemmas, not with a fragment predicate. -/
structure BackendParts (isa : Spec.Mach.LTS) (reds : RedsBackend isa.St)
    (model : NativeModel isa.St World) (block : List Std.U8 → Nat → beamc_core.mach.MachOp → Prop)
    (st : Stages) (img obj : Image) (external : Exports) (target : FullSsa.Program) : Type where
  /-- [W] The `FullSsa` meaning of the program instruction selection reads. -/
  lowered : FullSsa.Program
  /-- [O] `P-LOWSEM-LINK` (C2): the lowered SSA program is in the `CoreToFullSsa` domain. Removed by
  C2's `lower_rt` simulation PR together with `P-LOWSEM`. Consumed by `BackendSim`, which is
  indexed by `lowered`. -/
  lowLinks : CoreToFullSsa.program (loweredProgram st.optimized st.low) external = some lowered
  /-- [O] `P-LOWSEM` (C2): `lower_rt` preserves the semantics of the optimizer output. Owner C2
  (`LowerRt*` simulations, after the liveness simulation). A large item: sub-tasks are the
  liveness simulation over the five faithful transfer functions and one lowering simulation per
  `lower_rt` rewrite family. Consumed by proof (`OpenObligations.lowRefines`). -/
  lowSem : ProgramPipelineSound model.runtime target lowered
  /-- [O] `LOW-BLOCK` (C2): `lower_rt` preserves blocking — a lowered run from a valid entry that
  blocks after some events is matched by an optimizer-output run that blocks after the same
  language-level events (`ProgramPipelineSound` covers finite prefixes and infinite runs only). -/
  lowBlocks : ∀ (call : ExportedCall) (process : Process World) t u, call.entry target = some t →
    call.entry lowered = some u →
    BlockRefinesAt (FullSsa.step model.runtime lowered) (FullSsa.step model.runtime target)
      (State.initial u process call.args) (State.initial t process call.args)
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
  per-op ISA lemmas of Front B V1.x): the bytes at the address of every straight-line op the
  selector produced implement it. No fragment predicate: an op whose `block` lemma does not
  exist yet keeps this open. Control, call and runtime ops are part of `MachEv` (G1) inside
  `BACKEND-COMPOSE`. -/
  encodedOps : ∀ i f k op, st.mach.functions.val[i]? = some f → f.ops.val[k]? = some op →
    Straight op → block img.text (opAddr i k) op
  /-- [G] `REDS-SITE` (Front B / B2): every reduction-check site recorded in the image decodes as
  the check sequence at every native state reachable from a booted state, so the event semantics
  never blocks there. Consumed only through `BACKEND-COMPOSE` (its `progress` deliverable): the
  native semantics takes `redsSites` as given, and a wrong site would block the model instead of
  the machine. -/
  redsSites : ∀ call process native, model.boot obj call process native →
    ∀ trace reached, EventPath (NativeEdge isa reds model obj) native trace reached →
      ∀ c, img.redsSites (reds.pc reached.cpu) = some c → ∃ taken t, reds.check reached.cpu c taken t

/-- What the GC premises give: at every reachable state of the lowered program, the rows the
collector reads cover every live tagged root (`CoversFull`), so a copying collection preserves
the program's values (`gc_preserves_full`). -/
def BackendParts.GcCovered {isa : Spec.Mach.LTS} {reds : RedsBackend isa.St}
    {model : NativeModel isa.St World}
    {block : List Std.U8 → Nat → beamc_core.mach.MachOp → Prop} {st : Stages} {img obj : Image}
    {external : Exports} {target : FullSsa.Program}
    (parts : BackendParts isa reds model block st img obj external target) : Prop :=
  ∀ s, ProgramReachable model.runtime parts.lowered s →
    SsaToMach.CoversFull (loweredProgram st.optimized st.low) s (parts.place s) (parts.frames s)

theorem BackendParts.gcCovered {isa : Spec.Mach.LTS} {reds : RedsBackend isa.St}
    {model : NativeModel isa.St World}
    {block : List Std.U8 → Nat → beamc_core.mach.MachOp → Prop} {st : Stages} {img obj : Image}
    {external : Exports} {target : FullSsa.Program}
    (parts : BackendParts isa reds model block st img obj external target) : parts.GcCovered :=
  fun s reachable => SsaToMach.covers_full_of_selection (parts.selectionRoots s reachable)
    parts.encodedRows (parts.frameReturns s reachable) (parts.collectorReads s reachable)

/-- **P-OBJ / driver**: the sections the production driver writes, as loaded, agree with the image
`compile_program` returns, which the encoder obligations are about. The production `beamc-driver` does not call
`compile_program`: it runs `pipeline.rs` (parallel per-function stages), the `v3_cache` and
`backend_cache` caches, and repacks stack maps, `pcln`, literals and boot tables in `obj_*`
(about 9k lines, not extracted). Removed by B2's `verify_object_tables` (V1.7d), which decodes
the final section bytes and compares them with the `compile_program` image, plus a cache-key
argument for the two caches. -/
def DriverAgrees (obj img : Image) : Prop :=
  obj.text = img.text ∧ obj.stackMap = img.stackMap ∧ obj.redsSites = img.redsSites

/-- What the backend composition has to deliver (fields tagged `[D]`, counted by
`top-obligations.sh` as deliverables of `BACKEND-COMPOSE`): a group selection over the final
bytes that simulates the program `lower_rt` hands to instruction selection (`lowered`, as in V2's
`verify_selection_sound`), starts at every booted entry, makes progress, and is
**complete** — every native
execution from a booted state is a prefix of a selected trace, and every native exit or return
ends a selected termination (gap G3: without `complete` / `terminal`, `group := False` satisfies
`TraceSelection` and constrains nothing). -/
structure BackendSim (isa : Spec.Mach.LTS) (reds : RedsBackend isa.St)
    (model : NativeModel isa.St World) (obj : Image) (lowered : FullSsa.Program) : Type where
  /-- [D] The reference register placement of the `FullSsa` frames. -/
  layout : SsaToMach.FullTrace.Placement
  /-- [D] The instruction groups of the final bytes and their simulation of the lowered program
  (V2 `MachEventSelection` + V1.6 `MachEv → ISA`). -/
  selection : TraceSelection isa model.abi model.runtime reds obj.redsSites
    (SsaToMach.FullTrace.step model.runtime lowered layout)
  /-- [D] A booted native state represents the lowered program's entry state of the same call. -/
  entry : ∀ call process native, model.boot obj call process native → ∀ point,
    call.entry lowered = some point → selection.represents (State.initial point process call.args) native
  /-- [D] Completeness (G3): every native execution is a prefix of a selected trace. -/
  complete : ∀ call process native, model.boot obj call process native →
    ∀ trace reached, EventPath (NativeEdge isa reds model obj) native trace reached →
      ∃ selected, SelectedTrace selection.group selection.stops native selected ∧ trace <+: selected
  /-- [D] Every native exit or return ends a selected termination. -/
  terminal : ∀ call process native, model.boot obj call process native →
    ∀ trace reached last final, EventPath (NativeEdge isa reds model obj) native trace reached →
      EventFinal model.abi reached last final →
      SelectedTermination selection.group selection.stops native (trace ++ last) final
  /-- [D] Native progress: a reachable native state takes a step or ends, so the final bytes
  never fall off the modelled semantics (undecodable bytes, a jump out of the code, a runtime
  boundary the ABI model does not cover). -/
  progress : ∀ call process native, model.boot obj call process native →
    ∀ trace reached, EventPath (NativeEdge isa reds model obj) native trace reached →
      (∃ events next, NativeEdge isa reds model obj reached events next) ∨
        ∃ last final, EventFinal model.abi reached last final
  /-- [D] Divergence: an infinite native execution from a booted state is matched by an infinite
  run of the lowered program with the same language-level events, or by a lowered run that blocks
  after exactly those events (a native process waiting in a loop for a message). -/
  diverges : ∀ call process native, model.boot obj call process native → ∀ point,
    call.entry lowered = some point → ∀ states events,
      NativeInfiniteRun (NativeEdge isa reds model obj) native states events →
      DivergeMatch (FullSsa.step model.runtime lowered) (State.initial point process call.args) events

/-! ## The optimizer -/

/-- The `FullSsa` meaning of `b` refines that of `a` (both in the `CoreToFullSsa` domain). -/
def StageRefines (runtime : Runtime World) (external : Exports) (a b : ssa.SsaProgram) : Prop :=
  ∃ before after, CoreToFullSsa.program a external = some before ∧
    CoreToFullSsa.program b external = some after ∧ ProgramPipelineSound runtime before after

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
      StageRefines runtime external p execution.foldChecked.p
  /-- [O] `OPT-INLINE-STAGE`: `opt_inline_tco`. (i) tco, bsm hoist: K2 rows 5–6. (ii) inline
  (Route B v2: callee unfolding). -/
  inlineStage : ∀ {stats}, opt.optimize_program_with_stats p plan = ok (.Ok (q, stats)) →
    ∀ execution : OptimizerPrefix.Execution p plan q stats,
      StageRefines runtime external execution.foldChecked.p execution.inlineChecked.p
  /-- [O] `OPT-SROA-STAGE`: `opt_sroa_dualabi`. (i) sroa: K2 row 7. (ii) dual_abi, redirect_all
  (Route B v2: ABI contract, wrapper unfolding). -/
  sroaStage : ∀ {stats}, opt.optimize_program_with_stats p plan = ok (.Ok (q, stats)) →
    ∀ execution : OptimizerPrefix.Execution p plan q stats,
      StageRefines runtime external execution.inlineChecked.p execution.specializationChecked.p
  /-- [O] `OPT-PREPARE-STAGE`: `opt_prepare_rounds` (i: canon_cmps, K2 row 8 input). -/
  prepareStage : ∀ {stats}, opt.optimize_program_with_stats p plan = ok (.Ok (q, stats)) →
    ∀ execution : OptimizerPrefix.Execution p plan q stats,
      StageRefines runtime external execution.specializationChecked.p execution.prepared.p
  /-- [O] `OPT-ROUNDS-FINISH-STAGE`: the scalar rounds and `opt_finish`. (i) scalar fold, unbox,
  peephole, gvn, licm, sink: K2 rows 8–14. (ii) spec_loops (Route B v1), spec_return (Route B v3:
  function contracts), remat (Route B v0), unroll (Route B v1). (c) forward
  (`ForwardAlias.forward_sound`, recorded finish mode only). -/
  finishStage : ∀ {stats}, opt.optimize_program_with_stats p plan = ok (.Ok (q, stats)) →
    ∀ execution : OptimizerPrefix.Execution p plan q stats,
      StageRefines runtime external execution.prepared.p q

/-! ## All open obligations of one compilation -/

/-- Every step from the decoded modules to the final bytes that is not proved on `main`. -/
structure OpenObligations (isa : Spec.Mach.LTS) (reds : RedsBackend isa.St)
    (model : NativeModel isa.St World)
    (block : List Std.U8 → Nat → beamc_core.mach.MachOp → Prop)
    (st : Stages) (plan : witness.ProgramWitness) (img obj : Image) : Type where
  -- Front end and lifter (Front C, lifter line)
  /-- [O] `DECODE-LIT` (Front C): the extracted ETF decoder accepts every literal table. A
  non-vacuity obligation: the proof does not use it, but without it a rejected table becomes `[]`,
  the source program gets stuck at its first literal and `SourceSafe` fails, so the theorem
  would say nothing about that program. -/
  literalsDecode : ∀ m ∈ st.beam.modules.val, ∃ values,
    Frontend.literalValues model.link m.literals.val = ok values
  /-- [O] `DECODE-PROJ` (Front C): the reference front end accepts every module, so the source
  program exists. Its failure means the module is outside the modelled BEAM fragment. -/
  sourceProjects : ∀ plan, BeamcCore.Lift.ssa.program.lift_prepare st.beam = ok (.Ok plan) →
    ∃ raw names, LiftSourceNames.projectModules model.link plan (moduleLiterals model.link st.beam.modules.val) = some (raw, names)
  /-- [O] `BOOT-EXPORT` (Front C / loader model): every entry the loader can start is an export of
  the source program. -/
  bootExported : ∀ source, SourceProgramOf model.link st.beam source →
    ∀ call process native, model.boot obj call process native →
      ∃ start, SourceBoot source call process start
  /-- [W] The imports seen by the linked lift. -/
  external : Exports
  /-- [W] The linked lifted program. -/
  lifted : LiftSsaExt.Program
  /-- [O] `LIFT-LINK` (lifter line): the lifter's output links. -/
  liftLinks : LiftSsaExt.program st.core external = some lifted
  /-- [O] `LIFT-REPR` (lifter line, `LiftVertical.Representable`): every linked row has a
  `FullSsa` form. -/
  liftRepresentable : LiftVertical.Representable lifted
  /-- [W] The linked entry state of each booted call. -/
  linkedStart : ExportedCall → Process World → State World
  /-- [W] Closure tail calls folded by the lifter. -/
  foldSites : Point → Bool
  /-- [O] `LIFT-AGREE` (lifter line): the source entry and the linked entry agree. -/
  liftAgrees : ∀ plan raw names, BeamcCore.Lift.ssa.program.lift_prepare st.beam = ok (.Ok plan) →
    LiftSourceNames.projectModules model.link plan (moduleLiterals model.link st.beam.modules.val) = some (raw, names) →
    ∀ call process native start, model.boot obj call process native →
      SourceBoot (LiftSourceNames.canonicalModules names raw) call process start →
      LiftMixed.StatesAgree st.core lifted start (linkedStart call process)
  /-- [O] `LIFT-COVER` (lifter line / Front C, `LiftReverse.Coverage`): every source step from a
  safe source entry is matched by a checked production site of the lifter. -/
  liftCoverage : ∀ plan raw names, BeamcCore.Lift.ssa.program.lift_prepare st.beam = ok (.Ok plan) →
    LiftSourceNames.projectModules model.link plan (moduleLiterals model.link st.beam.modules.val) = some (raw, names) →
    ∀ call process native start, model.boot obj call process native →
      SourceBoot (LiftSourceNames.canonicalModules names raw) call process start →
      SourceSafe model.runtime (LiftSourceNames.canonicalModules names raw) start →
      LiftReverse.Coverage st.core model.runtime
        (LiftIndirect.foldClosureTails foldSites (LiftSourceNames.canonicalModules names raw))
        lifted start (some (linkedStart call process))
  /-- [O] `LIFT-DIVERGE` (lifter line / Front C): an infinite run of the lifted program from a booted
  entry is matched by an infinite source run with the same language-level events, or by a source
  run that blocks after exactly those events. The finite half is `LIFT-COVER`; nothing on `main`
  states the infinite half of the lift hop. -/
  liftDiverges : ∀ plan raw names, BeamcCore.Lift.ssa.program.lift_prepare st.beam = ok (.Ok plan) →
    LiftSourceNames.projectModules model.link plan (moduleLiterals model.link st.beam.modules.val) =
      some (raw, names) →
    ∀ call process native start, model.boot obj call process native →
      SourceBoot (LiftSourceNames.canonicalModules names raw) call process start →
      SourceSafe model.runtime (LiftSourceNames.canonicalModules names raw) start →
      DivergeRefinesAt (FullSsa.step model.runtime (LiftVertical.project lifted))
        (LiftGuard.sourceStep model.runtime (LiftSourceNames.canonicalModules names raw))
        (linkedStart call process) start
  /-- [O] `LIFT-BLOCK` (lifter line / Front C): a lifted run from a booted entry that blocks is
  matched by a source run that blocks after the same language-level events. -/
  liftBlocks : ∀ plan raw names, BeamcCore.Lift.ssa.program.lift_prepare st.beam = ok (.Ok plan) →
    LiftSourceNames.projectModules model.link plan (moduleLiterals model.link st.beam.modules.val) =
      some (raw, names) →
    ∀ call process native start, model.boot obj call process native →
      SourceBoot (LiftSourceNames.canonicalModules names raw) call process start →
      SourceSafe model.runtime (LiftSourceNames.canonicalModules names raw) start →
      BlockRefinesAt (FullSsa.step model.runtime (LiftVertical.project lifted))
        (LiftGuard.sourceStep model.runtime (LiftSourceNames.canonicalModules names raw))
        (linkedStart call process) start
  -- Optimizer (Front K / K2). The composition of the stages is proved: `OpenObligations.optRefines`.
  /-- [W] The `FullSsa` meaning of the lifter output. -/
  input : FullSsa.Program
  /-- [O] `OPT-IN-LINK` (Front K / lifter line): the lifter output is in the `CoreToFullSsa` domain. -/
  inputLinks : CoreToFullSsa.program st.core external = some input
  /-- [O] `OPT-RTLINK` (Front C, with `M5`): the lifter output's atom table agrees with the
  runtime's (`FullSsa.Program.RuntimeLinked`). -/
  inputRuntimeLinked : input.RuntimeLinked model.runtime
  /-- [W] The `FullSsa` meaning of the optimizer output. -/
  target : FullSsa.Program
  /-- [O] `OPT-OUT-LINK` (Front K): the optimizer output is in the `CoreToFullSsa` domain. -/
  outputLinks : CoreToFullSsa.program st.optimized external = some target
  /-- [W] The optimized entry state of each booted call. -/
  optimizedStart : ExportedCall → Process World → State World
  /-- [O] `OPT-ENTRY` (Front K / loader model): a booted call is a valid exported call of the
  lifter output and of the optimizer output, and the linked and optimized entry states are the
  initial states at those entries. -/
  entries : ∀ call process native, model.boot obj call process native →
    ∃ s t, call.ValidFor input ∧ call.entry input = some s ∧ call.entry target = some t ∧
      linkedStart call process = State.initial s process call.args ∧
      optimizedStart call process = State.initial t process call.args
  /-- [O] `OPT-BLOCK` (Front K / K2): the optimizer preserves blocking from each valid entry
  (`ProgramPipelineSound` covers finite prefixes and infinite runs only). -/
  optBlocks : ∀ (call : ExportedCall) (process : Process World) s t, call.entry input = some s →
    call.entry target = some t →
    BlockRefinesAt (FullSsa.step model.runtime target) (FullSsa.step model.runtime input)
      (State.initial t process call.args) (State.initial s process call.args)
  /-- [S] The optimizer stages of the actual invocation. -/
  optimizer : OptimizerParts model.runtime st.core st.optimized plan external
  -- Backend: lower_rt, instruction selection, GC, encoding (C2, V2, Front B, B2)
  /-- [S] The backend pieces stated on the actual `lower_rt` / `mach` outputs and image. -/
  backend : BackendParts isa reds model block st img obj external target
  /-- [O] `BACKEND-COMPOSE` (nobody yet; proposed V2 with Front B V1.6 and C2): the backend pieces
  compose into a complete group selection of the final bytes. This is where the premises that
  cannot be stated on `main` live: the value part of `P-RA-LIVE` and `P-REPR`
  (`SafepointRelFull`: the root locations hold the current values, `FullVal` ↦ heap words, V2 gap
  G2), `P-SPREL`, `P-OPND` (operands of a safepoint call are not roots), the Mach event semantics
  `MachEv` (G1) with the ISA meaning of control, call and runtime ops, relating the witnesses `spAt` / `place` /
  `frames` to native states, and the use of `gc_preserves_full` (C2) with the coverage it is
  handed (`GcCovered`, proved from the GC fields by `covers_full_of_selection`). -/
  compose : (parts : BackendParts isa reds model block st img obj external target) →
    parts.GcCovered → DriverAgrees obj img → model.Coherent → BackendSim isa reds model obj parts.lowered

theorem StageRefines.trans {runtime : Runtime World} {external : Exports} {a b c : ssa.SsaProgram}
    (first : StageRefines runtime external a b) (second : StageRefines runtime external b c) :
    StageRefines runtime external a c := by
  obtain ⟨A, B, ha, hb, ab⟩ := first
  obtain ⟨B', C, hb', hc, bc⟩ := second
  obtain rfl := Option.some.inj (hb.symm.trans hb')
  exact ⟨A, C, ha, hc, ab.trans bc⟩

/-- The stages chain into one refinement of the optimizer's input by its output. -/
theorem OptimizerParts.refines {runtime : Runtime World} {p q : ssa.SsaProgram}
    {plan : witness.ProgramWitness} {external : Exports}
    (parts : OptimizerParts runtime p q plan external)
    (ran : opt.optimize_program p plan = ok (.Ok q)) : StageRefines runtime external p q := by
  unfold opt.optimize_program at ran
  obtain ⟨result, withStats, matched⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp ran
  cases result with
  | Err error => cases ok_injective matched
  | Ok pair =>
    obtain ⟨output, stats⟩ := pair
    cases ok_injective matched
    obtain ⟨execution⟩ := OptimizerPrefix.execution_of_run withStats
    exact (((parts.foldStage withStats execution).trans (parts.inlineStage withStats execution)).trans
      ((parts.sroaStage withStats execution).trans (parts.prepareStage withStats execution))).trans
      (parts.finishStage withStats execution)

/-- **The optimizer hop** (formerly obligation `OPT-COMPOSE`): from each booted entry, the
optimizer output refines the lifted program. -/
theorem OpenObligations.optRefines {isa : Spec.Mach.LTS} {reds : RedsBackend isa.St}
    {model : NativeModel isa.St World}
    {block : List Std.U8 → Nat → beamc_core.mach.MachOp → Prop} {st : Stages}
    {plan : witness.ProgramWitness} {img obj : Image}
    (obligations : OpenObligations isa reds model block st plan img obj)
    (ran : opt.optimize_program st.core plan = ok (.Ok st.optimized))
    {call : ExportedCall} {process : Process World} {native : EventState isa.St World}
    (booted : model.boot obj call process native) :
    ForwardRewrite.Refines model.runtime (LiftVertical.project obligations.lifted) obligations.target
      (obligations.linkedStart call process) (obligations.optimizedStart call process) := by
  obtain ⟨s, t, valid, hs, ht, linked, optimized⟩ := obligations.entries call process native booted
  obtain ⟨A, B, ha, hb, sound⟩ := obligations.optimizer.refines ran
  obtain rfl := Option.some.inj (ha.symm.trans obligations.inputLinks)
  obtain rfl := Option.some.inj (hb.symm.trans obligations.outputLinks)
  rw [linked, optimized, (LiftVertical.linked_project_eq obligations.liftLinks obligations.inputLinks).2]
  exact BeamcProofs.Opt.FullPassSound.forward_refines_of_observable
    (sound.finite obligations.inputRuntimeLinked call process valid ht hs)

/-- **The `lower_rt` hop** (proved from `P-LOWSEM`): from each booted entry, the lowered program
refines the lifted program, starting at the lowered program's entry of the same call. -/
theorem OpenObligations.lowRefines {isa : Spec.Mach.LTS} {reds : RedsBackend isa.St}
    {model : NativeModel isa.St World}
    {block : List Std.U8 → Nat → beamc_core.mach.MachOp → Prop} {st : Stages}
    {plan : witness.ProgramWitness} {img obj : Image}
    (obligations : OpenObligations isa reds model block st plan img obj)
    (ran : opt.optimize_program st.core plan = ok (.Ok st.optimized))
    {call : ExportedCall} {process : Process World} {native : EventState isa.St World}
    (booted : model.boot obj call process native) :
    ∃ point, call.entry obligations.backend.lowered = some point ∧
      ForwardRewrite.Refines model.runtime (LiftVertical.project obligations.lifted)
        obligations.backend.lowered (obligations.linkedStart call process)
        (State.initial point process call.args) ∧
      InfiniteTraceRefinesAt (FullSsa.step model.runtime obligations.backend.lowered)
        (FullSsa.step model.runtime (LiftVertical.project obligations.lifted))
        (State.initial point process call.args) (obligations.linkedStart call process) ∧
      BlockRefinesAt (FullSsa.step model.runtime obligations.backend.lowered)
        (FullSsa.step model.runtime (LiftVertical.project obligations.lifted))
        (State.initial point process call.args) (obligations.linkedStart call process) := by
  have hop := obligations.optRefines ran booted
  obtain ⟨s, t, valid, hs, ht, linked, optimized⟩ := obligations.entries call process native booted
  rw [optimized] at hop
  obtain ⟨A, B, ha, hb, sound⟩ := obligations.optimizer.refines ran
  obtain rfl := Option.some.inj (ha.symm.trans obligations.inputLinks)
  obtain rfl := Option.some.inj (hb.symm.trans obligations.outputLinks)
  have lowSem := obligations.backend.lowSem
  have present : (call.entry obligations.backend.lowered).isSome := by
    rw [lowSem.exports call, ht]; rfl
  obtain ⟨point, hp⟩ := Option.isSome_iff_exists.mp present
  have linkedTarget : obligations.target.RuntimeLinked model.runtime :=
    FullSsa.Program.runtimeLinked_of_atoms sound.atoms obligations.inputRuntimeLinked
  have validTarget : call.ValidFor obligations.target := by
    unfold ExportedCall.ValidFor at valid ⊢
    rw [sound.signatures]
    exact valid
  have infinite := (lowSem.infinite linkedTarget call process validTarget hp ht).trans
    (sound.infinite obligations.inputRuntimeLinked call process valid ht hs)
  have blocks := (obligations.backend.lowBlocks call process t point ht hp).trans
    (obligations.optBlocks call process s t hs ht)
  rw [← (LiftVertical.linked_project_eq obligations.liftLinks obligations.inputLinks).2, ← linked]
    at infinite blocks
  exact ⟨point, hp, hop.trans (BeamcProofs.Opt.FullPassSound.forward_refines_of_observable
    (lowSem.finite linkedTarget call process validTarget hp ht)), infinite, blocks⟩

/-! ## From the driver's output to one compilation -/

/-- The obligations of one driver run `driver raw target witness = some obj`: the unextracted
production functions decompose as the Rust code says, and every compilation they denote meets
`OpenObligations`. -/
structure EndToEndObligations (isa : Spec.Mach.LTS) (reds : RedsBackend isa.St)
    (model : NativeModel isa.St World)
    (block : List Std.U8 → Nat → beamc_core.mach.MachOp → Prop) (prod : Production)
    (raw : List (Slice Std.U8)) (target : Target) (witness : witness.ProgramWitness)
    (obj : Image) : Type where
  /-- [O] `ORCH` (proposed Front K, next extraction sync): `compile_program` is the extracted
  stages followed by `encode_program` / `attach`, exactly as `lib.rs:41-71` orders them. Becomes
  `rfl`-level once the orchestration (without `encode`) is in an extracted slice. -/
  orchestration : ∀ img, prod.compileProgram raw target witness = some img →
    ∃ st, CompileSpec raw target witness (prod.reflectedIds st.low raw) st ∧
      prod.encodeProgram raw st.mach target = some img
  /-- [O] `DRIVER` (B2 V1.7d `verify_object_tables` + cache-key argument): what the driver wrote is
  what `compile_program` returns (`DriverAgrees`, which also covers `P-OBJ`). -/
  driver : prod.driver raw target witness = some obj →
    ∃ img, prod.compileProgram raw target witness = some img ∧ DriverAgrees obj img
  /-- [S] The open obligations of the compilation the driver run denotes. -/
  compilation : ∀ st img, CompileSpec raw target witness (prod.reflectedIds st.low raw) st →
    prod.encodeProgram raw st.mach target = some img → DriverAgrees obj img →
    OpenObligations isa reds model block st witness img obj

end BeamcProofs.Top
