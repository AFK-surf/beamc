"""Census of what the top-level theorem (`BeamcProofs/Top.lean`) still assumes.

Run through `proofs/scripts/top-obligations.sh`. Two parts:

1. Lean census (mechanical). Each field of `EndToEndObligations`, `OpenObligations`,
   `OptimizerParts`, `BackendParts` and `BackendSim` (`BeamcProofs/Top/Obligations.lean`) must
   start its docstring with a tag:
     [O] obligation   [G] sub-goal (only feeds `BACKEND-COMPOSE`; does not lower what remains)
     [W] witness      [S] sub-structure (must name a registered structure)
     [D] deliverable of `BACKEND-COMPOSE` (only in `BackendSim`)
   An untagged or unparsable field, `extends`, a misplaced `[D]` or an unregistered `[S]` fails.

2. Layered count of open items (the scoreboard number). Lean fields are expanded where one field
   stands for many items; rows marked `non-mechanical` come from the explicit lists below
   (agreed across the lines), not from Lean.
"""
import re
import sys

GROUPS = ["EndToEndObligations", "OpenObligations", "OptimizerParts", "BackendParts"]
ALL = GROUPS + ["BackendSim"]

# Layer 1: BACKEND-COMPOSE = the BackendSim deliverables (Lean) + these premises (non-mechanical).
# P-REPR (G2) and MachEv (G1) are sub-tasks 1-2 of V2's decomposition of `simulates` (WEIGHTS) and
# are counted there; the byte facts of call / runtime / frame ops are the MachEv layer.
COMPOSE_PREMISES = [
    "P-SPREL: root locations hold the current values (SafepointRelFull; value part of P-RA-LIVE)",
    "P-OPND: operands of a safepoint call are not roots",
    "binding the GC witnesses (spAt, place, frameRA, frames) to native states",
    "binding the ENCODE witness opAddr to the image layout the selection's groups run over (B2, V1.9: verify_encoded soundness supplies the real opAddr and non-empty byte spans; until then opAddr is a free witness and an empty span meets block)",
    "using gc_preserves_full with the coverage GcCovered hands over",
    "binding the Mach env (prims, syms, div configuration) to the image's tables and patched fields (B2, V1.9 field checks; V2 for the call/ret env switch in MachEv)",
    "using ISA determinism to match every native run: x86/A64 LTS are deterministic within the EffPre fragment (x86_step_det / a64_step_det; the only nondeterministic rules, the NaN self-subtractions, are excluded by binEnabled: x86_floatSD_not_nanSelf / a64_fpBin_not_nanSelf), and star_nil_comparable turns a block's run into every run",
]
# Layer 3: optimizer stages expanded. The input premises of proved passes are read from
# `Top/OptimizerInputs.lean` (mechanical: every row names a Lean field resolved at build time);
# the Route B validators and the forward wiring are still an explicit list (non-mechanical).
OPTIMIZER_ITEMS = (
    ["Route B validator soundness: " + p for p in
     ["schedule", "inline", "dual_abi + redirect_all", "spec_loops", "spec_return", "remat", "unroll"]]
    + ["forward: wire ForwardAlias.forward_sound into the default finish stage"]
)


# OPT-EXT (rule R8): production optimizer pass theorems whose closed form covers
# only reference programs (no `FullSsa.Block.ext` row, no saved protected call). Weight = number of rows.
# Paths are under proofs/BeamcProofs/; each row cites the line of the restricting statement or definition.
#   [SA]  StateAgreement premise (ProgramSimulation FrameAgreement / ContinuationAgreement.plain)
#   [CR]  reachability from `CoreToFullSsa.program` (reference_code_shape: ReferenceBlock is False on ext)
#   [REL] the pass relation's own definition
OPT_EXT_ITEMS = [
    ("Dce", "CR/SA", "Opt/FullPassSound/Dce/WholeExecution.lean:98 (empty_reference_handlers); Opt/FullPassSound/ExtractedCorePassesFullTrace.lean:299"),
    ("Tco", "REL", "Opt/Extracted/TcoBridge.lean:349 (TcoFrameRel), :391 (TcoContRel)"),
    ("Fold (OptFoldStatic / Peephole / FoldLiteral)", "CR", "Opt/Extracted/OptFoldStaticStage.lean:139-140; Opt/Extracted/PeepholeStage.lean:189-190; Opt/Extracted/FoldLiteralStage.lean:211-212"),
    ("Gvn", "CR", "Opt/FullPassSound/Gvn/ActivationHistory.lean:420 (NoReferenceHandlers)"),
    ("Licm", "CR", "Opt/FullPassSound/Licm/RoundRelation.lean:183 (empty_reference_handlers)"),
    ("Sink", "REL", "Opt/Extracted/SinkLock.lean:49-51; Opt/Extracted/SinkLockCode.lean:75 (ReferenceBlock)"),
    ("Sroa", "REL", "Opt/Extracted/SroaLock.lean:102-103; Opt/Extracted/SroaLockTerm.lean:181 / SroaViewTerm.lean:295 (MovedBlock ext = False)"),
    ("SroaPhis", "CR", "Opt/Extracted/SroaPhisRefinement.lean:114-115"),
    ("MergeBlocks", "REL/CR", "Opt/Extracted/MergeBlocksMotionStep.lean:42-43; Opt/Extracted/MergeBlocksMotionProgram.lean (CallsFixed ext = False)"),
    ("Bsm / Hoist", "REL/CR", "Opt/Extracted/BsmRefinement.lean:3893 (HoistContRel); Opt/Extracted/BsmProgramInstantiation.lean:159-160"),
    ("RemoveUnreachable", "REL", "Opt/Extracted/RemoveUnreachableBridge.lean:106 (RuFrameRel), :130 (RuContRel.plain)"),
    ("UnboxInts", "REL", "Opt/Extracted/UnboxIntsBridge.lean:1050, :1148"),
    ("UnboxFloats", "REL", "Opt/Extracted/UnboxFloatsBridge.lean:902, :957"),
    ("SpecLoop", "CR", "Opt/Extracted/SpecLoopRefinement.lean:139-140"),
    ("Escape / LocalFixpoint", "CR", "Opt/FullPassSound/ExtractedEscapeFullTrace.lean:37"),
    ("CanonCmps (closed)", "CR", "Opt/Extracted/CanonCmpsRefinement.lean:54"),
    # Rows below share one root: preemption_of_core_lowering (Opt/FullPassSound/All12/AutoBoundary.lean:13)
    # -> Gvn.reference_preemption (Opt/FullPassSound/Gvn/ReferencePreemption.lean:484), proved for reference
    # code only. A preemption certificate for programs with ext rows removes all 7 rows together.
    ("Inline (closed)", "CR, preemption root", "Opt/FullPassSound/All12/ExtractedStages.lean:1500"),
    ("Specret (closed)", "CR, preemption root", "Opt/FullPassSound/All12/ExtractedStages.lean:1637"),
    ("DualAbi (closed)", "CR, preemption root", "Opt/FullPassSound/All12/ExtractedStages.lean:1863, :1902"),
    ("ForwardRewrite (closed)", "CR, preemption root", "Opt/FullPassSound/All12/ExtractedStages.lean:1725"),
    ("InlineResolve (closed)", "CR, preemption root", "Opt/FullPassSound/All12/ExtractedStages.lean:1542"),
    ("NativeTco (closed)", "CR, preemption root", "Opt/FullPassSound/All12/ExtractedStages.lean:1592"),
    ("UnrollCounted (closed)", "CR, preemption root", "Opt/FullPassSound/All12/ExtractedStages.lean:2104"),
]
# Next to LIFT-HOP: FullSsa saves a protected call's exception edge on the continuation
# (Continuation.callHandler); LiftSsaExt still keeps it in the saved frame and reads it back through the
# program-dependent `returnCaller` (Sim/BeamToSsa/LiftSsaExt.lean). The two encodings are not yet bridged.
LIFT_BRIDGE = "LIFT-CAUGHTCALL-BRIDGE: relate LiftSsaExt's caughtCall encoding (handler in the saved frame, returnCaller) to FullSsa's (Continuation.callHandler)"


# Layer 4: DRIVER expanded (non-mechanical).
DRIVER_ITEMS = [
    "verify_object_tables (B2 V1.7d): decode the final sections and compare with the image",
    "cache-key argument for backend_cache (note: backend_cache::build_id is still path + size + mtime, so a replaced compiler binary can share entries; B2 V1.7b makes it a content hash)",
]
# Mach -> ISA (the ENCODE scope). MachOp constructors split five ways (EffectOp and EnvEffectOp
# are read from Top/Obligations.lean); the script checks the split is a partition of the
# extracted MachOp. EnvEffectOp ops (DivRem, LeaSym, PrimDesc, FloatNeg) have an effOp meaning and block
# lemmas whose premise is the Mach env agreeing with the target and the image's patched fields
# (EncodedPatched*); one row per (op, ISA) until Top's block takes that premise (V5). ENCODE quantifies over EffectOp only; per-op block lemmas are read from
# FragX86 / FragA64 (the per-op lemmas on the extracted emit_op, which production calls op by op).
MACH_CONTROL = ["Label", "Jmp", "Jcc"]
# Their meaning is part of MachEv (G1); one row per (op, ISA) for the byte facts MachEv needs.
# Fixups: func_fixups / branch islands (CallFunc, TailJmpFunc) and switch tables (TailJmpInd,
# B3's SWITCH-TABLE) are checked by verify_encoded itself (ENCODE, V1.9); B2's opaque rows
# rt-thunk, grow, sites and shared stubs cover the unextracted expected bytes.
# MachEv ops whose production bytes have ISA-level facts (EncodedEv*, Front B V1.2 Trap, V1.4).
EV_COVERED = {}
# Each EncodedEv* arm must name an op listed here, and every listed theorem must exist.
EV_LEMMA_FILES = {
    "x86_64": ["X86Frame.lean", "X86FrameEmit.lean", "X86FrameMachEv.lean", "Trap.lean"],
    "aarch64": ["A64Frame.lean", "A64Grow.lean", "A64FrameEv.lean", "Trap.lean"],
}
EV_LEMMAS = {
    "x86_64": {"FrameEnter": ["x86_emit_frameEnter", "x86_frameEnter_machEv"],
               "FrameExit": ["x86_emit_frameExit", "x86_frameExit_machEv"],
               "Ret": ["x86_emit_ret", "x86_ret_run"],
               "GrowStack": ["x86_emit_growStack", "x86_growStack_prefix_run", "x86_growStack_suffix_run"],
               "Trap": ["x86_emit_trap", "ud2_no_step"]},
    "aarch64": {"FrameEnter": ["a64_emit_frameEnter", "a64_emit_frameEnter_machEv"],
                "FrameExit": ["a64_emit_frameExit", "a64_emit_frameExit_machEv"],
                "Ret": ["a64_emit_ret"],
                "GrowStack": ["a64_emit_growStack", "a64_grow_prefix_run", "a64_grow_suffix_run"],
                "Trap": ["a64_emit_trap", "brk0_no_step"]},
}
MACH_EVENT_OPS = ["CallFunc", "CallRt", "TailJmpFunc", "GrowStack", "FrameEnter", "FrameExit", "Ret",
                  "Trap", "CallInd", "TailJmpInd"]
# Data ops effOp does not model yet: one row per (op, ISA) for effOp semantics + block lemma
# (empty since V1.2 gave LoadIdx, FloatNeg and FloatCmp their effOp meaning).
# (LeaSym's relocation and PrimDesc's patched ID are now the env-premise rows above; their
# unextracted parts are B2's opaque rows sym-names, prim and witness-prims.)
MACH_DATA_NO_EFFECT = []
# Byte facts of the production encoder that the per-op lemmas do not give.
ENCODE_GAPS = [
    "ENC-X86-REL8 (B2, V1.9; Front B's ISA part is done): x86 Jmp/Jcc bytes after x86_relax (rel32 shortened to rel8, code moved); what is left is an X86Layout over the relaxed bytes, built by verify_encoded",
    "ENC-A64-BRANCH (Front B + B2): A64 Jmp/Jcc bytes after relax_with_tbz and the a64_pairs fused groups (cbz / tbz); B2's opaque row a64-pair is the validator side",
    "ENC-X86-SIDE (Front B): side conditions of the x86 straight-op lemmas (emitter buffer bound, the register ranges and side conditions of each Encoded* branch, including LoadIdx index != rsp: i.val != 4, since SIB index 100 without REX.X means no index; the selector today uses only s0 = r10 there, mach.rs LoadIdx selection) shown for every op the selector emits; and of the V1.4 frame lemmas: 8 * |saved CSRs| <= frame < 2^31, saved_csr_mask < 8 (frame_size_for_csr / MAX_FRAME_BYTES make them true; not yet proved from them)",
    "ENC-A64-SIDE (Front B): side conditions of the A64 straight-op lemmas (the hnf no-fusion premise, FragA64 register ranges) shown for every op the selector emits; and of the V1.4 frame lemmas: A64FrameOk (frame % 8 = 0, 8 * (|saved| + 1) <= frame <= 32768; true by frame_size_for_csr / MAX_FRAME_BYTES, not yet proved from them)",
    "EV-BRIDGE (Front B + V2): Ret, GrowStack and Trap have ISA run facts (x86_ret_run / a64_emit_ret, the grow prefix/suffix runs, ud2_no_step / brk0_no_step) but no theorem yet connects them to MachEv's ret / grow / trap edges (Ret needs retAddr from the layout witness, B2 V1.9); FrameEnter / FrameExit are bridged (x86_frameEnter_machEv, a64_frameEnter_post, ...)",
]
# Scope: one row per translation validator the conclusion relies on that does not run in a default
# build. The conclusion covers only builds in which it ran. A row is deleted when the
# validator is on by default and covers the cache path; it goes on by default once its cost is
# within budget (cold build <= 7 %) or the project owner decides so. Same class, to be added when they
# land if off by default: Route B (an off-by-default validation beyond --strict-opt-verify's
# keep-input fallback, which is inside the theorem) and V2 verify_selection.
SCOPE_VERIFY = [
    "SCOPE-VERIFY-ENCODED (B2): verify_encoded (V1.7a) is off by default (--verify-encoded / BEAMC_VERIFY_ENCODED=1; README R-CACHE-0); with it on, cache hits for encoded code are not used until V1.7b covers the cache path",
]
# Spec / production mismatches found by the lines (non-mechanical): the Lean semantics disagrees
# with what production does; each closes by changing the spec or by an invariant every pass keeps.
SPEC_MISMATCH = [
]
# Layer 5: large items; their sub-task counts are owned by the line (non-mechanical).
# Weights (rule R8): a field that merged several earlier items carries their number,
# so merging never lowers OPEN TOTAL; once its owner splits it into sub-tasks the weight becomes
# that count (raised or lowered only by the owner's PR, with the reason). Fields not listed weigh 1.
# lowHop (C2): one entry per open sub-task; a PR that discharges one deletes its line.
# Discharged: L2 insert_cycle_reductions, L3 rebuild_heap_checks (LowerRtResumable.inserted_stage /
# rebuilt_stage), L5 literal_placement (LowerRtLiteralTrace.apply_moves_stage); per replaced function.
LOWHOP_OPEN = [
    "L1 split_wide_ops",
    "L4 elide_float_checks",
    "L6 composition (per-function stages chained by StageResumable.trans, all functions and families)",
    "L6b literal_placement::sink unfolding (review of #940/#944): split `sink input = ok output` into its extracted plan/apply_moves case (has_large_pool = true, covered by apply_moves_stage) and the small-pool identity case (has_large_pool = false => plan empty => apply_moves identity); plus the model <-> extraction equation LowerRtPlacement.rebuildHeapChecks = extracted lower_rt.rebuild_heap_checks (removable by extraction)",
    "L-LIVE-D1 LiveStepSound beyond the current CoreToFullSsa image (lead ruling 2026-12-10): LiveStep.live_step uses reachable_no_handlers / reachable_no_call_handler (no handler, no caught call, no extended row in the image); when D1 adds extended rows, exception calls and handlers, add the extended-row and handler branches (relation and statement unchanged); .blocked / receive / wait are handled only structurally today (no translated step blocks) and must be covered for real; LiveRoots.reachable_caller_sites / stateRel_of_rootsKept(_term) rely on the same image (instr_not_ext; grow_raise uses NoReferenceHandlers): after D1 Grow must also cover pushes with a callHandler, unwinding to a handler frame, and the extended-row branches",
]
WEIGHTS = {
    "liftHop": (6, "absorbed: LIFT-AGREE, LIFT-COVER, LIFT-DIVERGE, LIFT-BLOCK, LIFT-REPR, RESUME-SCOPE lift (#925); Front C decomposition pending"),
    "lowHop": (len(LOWHOP_OPEN), "owner decomposition: C2 L1-L6, open: " + "; ".join(LOWHOP_OPEN) + "; absorbed P-LOWSEM, LOW-BLOCK, RESUME-SCOPE lower_rt = 3"),
    "simulates": (9, "owner decomposition: V2 G1 MachEv, G2 FullRepr (P-REPR), L1 37 MachOp symbolic steps (on x86 with the Mach env instantiated as logicFlags = shiftFlags = true, which the peephole CmpRI 0 elimination in mach/peephole.rs relies on: CmpZeroFlags::All / ZeroOnly must match flags := (r, 0) / xflags := zero r; the Mach-to-ISA side is proved for both values), L2 SSA symbolic semantics vs FullSsa.exec* (closes only when it holds for the extracted ssa_sym definitions, or the hand-written SsaSym/Mirror.lean is proved equal to them; theorems about the mirror alone do not lower this weight), L3 representation rewrite rules, L4 R-RT contracts into EventABI, L5 traversal + block-entry contract E(c), in-block loop lexicographic rank, L7 SelectionRootsSound; G1/G2 moved here from the compose premises"),
}
# Items the optimizer stage instances absorbed (#925); replaced by K2 / Route B decomposition.
OPTIMIZER_ABSORBED = ["OPT-BLOCK", "OPT-OUT-LINK", "RESUME-SCOPE optimizer"]

LARGE = {
    "lowHop": "C2, sub-tasks LOWHOP_OPEN (L2, L3, L5 discharged); blocked by D1 (Front C: CoreToFullSsa coverage of MakeCons / Recv* / exc calls / Switch / Raise)",
    "liftHop": "lifter / Front C: a backward ResumableHop from the checked lifter sites (LiftReverse.Coverage) with resumed states related; sub-task count: Front C (pending)",
}
META_REMOVABLE = [
    ("META-EXTRACT-ORCH", "Production.compileProgram / reflectedIds are the extractions of lib.rs:41 / module_reflection.rs:90"),
    ("META-EXTRACT-ENCODE", "Production.encodeProgram is the extraction of encode_program + module_reflection::attach"),
    ("META-REFLECT", "stripReflection is ModuleReflection::from_module's effect on the module (take Attr / CInf)"),
    ("META-IMAGE", "an Image is a CompiledProgram as loaded: text with relocations applied, tables by address"),
]
# ASSUMED-DRIVER: assertions about driver code that is not extracted. Each has a
# constructive argument and tests but no Lean proof; it is neither an open formal obligation nor
# permanently trusted. Every entry says what would have to be extracted to prove it. Moving an
# item here from OPEN TOTAL is not proof progress: reports give all three numbers.
ASSUMED_DRIVER = [
    ("META-DRIVER", "Production.driver is the composition beamc-driver performs (read modules, compile_program, encode, write the object, invoke the linker)",
     "extract beamc-driver's build path (main.rs / build.rs) up to the linker invocation"),
    ("META-V3-SER", "v3_cache::KeyedContext::serialize is injective: tagged, length-prefixed, exhaustive destructuring; left inverse KeyedContext::decode (tests keyed_context_round_trips, keyed_context_every_field_changes_key, corpus v3_scalar_steps_read_only_keyed_context); unextracted driver code",
     "move KeyedContext and its serializer into beamc-core (extracted) and prove decode ∘ serialize = some"),
    ("META-V3-RUNNER", "a V3 cache entry is run_local(ctx): the runner reads only its KeyedContext. Its neutral shell is materialized from ctx alone, including the function table's length (ctx.table_len(), one past the largest id ctx names; this replaces the program's function count n of the earlier design, so the length is in the key too). Release builds check once per worker that the shell is all placeholders again after its batch, else none of that worker's results is used. Residual: the shell's atom table / literal pool lengths are not from ctx, read only as bounds of ids ctx names (audit_keyed_context runs the minimal, production-length and padded tables). Functions that append clones run globally and are never cached as bodies",
     "extract run_local and the neutral-shell materialization (or move the runner into beamc-core) and prove its result depends only on the context"),
    ("META-V3-BIND", "a V3 hit is used only if its bytes end in SHA-256(tag || key || entry), else a counted miss (v3_entry_bound_to_key_rejects_altered_entries). The digest has no secret: it catches torn, truncated or misplaced bytes, not a writer of the cache directory. Premise TCB-CACHE-DIR: the cache directory is written only by beamc processes. With it and TCB-SHA256: hit => the entry bytes are R(ctx) for the same ctx",
     "extract decode_outcome's digest check (SHA-256 itself stays TCB-SHA256)"),
]
TCB = [
    ("TCB-LINK", "the system linker and the runtime loader place the object as Image describes (relocations applied, tables by address)"),
    ("META-LOAD", "NativeModel.boot covers exactly every beamrt start at an exported function (non-empty); closure starts are the open item BOOT-CLOSURE"),
    ("TCB-ORACLE", "single-process semantics: message arrival, send, spawn, links / monitors, registered names and ETS exist only in World and the oracles runtime.invokeBif / send / wait, which are faithful to beamrt; and the native wait (a runtime call, ABI to be fixed by V2's R-RT-RecvWait) agrees with runtime.wait. The other agreements of the ABI with the oracle (send, recv, apply / fun calls) are the explicit premise NativeModel.Coherent, not part of the TCB"),
    ("META-RT", "NativeModel.abi / .runtime are faithful to beamrt: R-GC-1, R-GC-CSR, V2's R-RT-*; abi marks exactly the runtime's exits and returns"),
    ("TCB-COMPILER-ID", "the V3 key's compiler identity compiler_id::compiler_digest() (SHA-256 of the running image's bytes: Linux /proc/self/exe; other Unix the own path with (dev, ino, size, mtime) checked before and after hashing, else no cache; OpenBSD no cache) is the binary actually running; residual on non-Linux: a replacement between exec and the first digest request (was META-V3-ID; not provable in Lean; backend_cache::build_id: B2 V1.7b)"),
    ("TCB-CACHE-DIR", "the v3_cache / backend_cache directories are written only by beamc processes (premise of META-V3-BIND: the entry digest has no secret, so it does not stop another writer)"),
    ("TCB-SHA256", "SHA-256 collision resistance: content-addressed backend_cache (B2 V1.7b) and v3_cache (Front K Route B §9b) keys"),
]


def fail(msg):
    sys.exit("top-obligations: " + msg)


def fields(src, struct):
    m = re.search(r"^structure %s\b(.*?)where\n(.*?)(?=^\S)" % struct, src, re.S | re.M)
    if not m:
        fail("structure %s not found" % struct)
    if re.search(r"\bextends\b", m.group(1)):
        fail("%s uses extends; inherited fields would be uncounted" % struct)
    body = m.group(2)
    lines = body.split("\n")
    out, doc = [], None
    i = 0
    while i < len(lines):
        line = lines[i]
        if line.startswith("  /--"):
            j = i
            while "-/" not in lines[j]:
                j += 1
            doc = " ".join(l.strip() for l in lines[i:j + 1])[4:-2].strip()
            i = j + 1
            continue
        if line.startswith("  --") or not line.strip():
            i += 1
            continue
        if re.match(r"^  \S", line):
            fm = re.match(r"^  ([A-Za-z_][A-Za-z_0-9']*)\s*(?=[:({\[])", line)
            if not fm:
                fail("%s: cannot parse field line: %s" % (struct, line.strip()))
            name = fm.group(1)
            if not doc or not re.match(r"\[[OGWSD]\]", doc):
                fail("%s.%s has no [O]/[G]/[W]/[S]/[D] tag" % (struct, name))
            tag = doc[1]
            if tag == "D" and struct != "BackendSim":
                fail("%s.%s: [D] outside BackendSim" % (struct, name))
            if struct == "BackendSim" and tag != "D":
                fail("BackendSim.%s must be [D]" % name)
            if tag == "S":
                j = i + 1
                text = line
                while j < len(lines) and lines[j].startswith("    "):
                    text += " " + lines[j].strip()
                    j += 1
                typ = text.split(":", 1)[1]
                used = [g for g in GROUPS if re.search(r"\b%s\b" % g, typ)]
                if len(used) != 1:
                    fail("%s.%s: [S] must have exactly one registered structure in its type" % (struct, name))
            ident = re.search(r"`([A-Z][A-Z0-9]*(?:-[A-Z0-9]+)*)`", doc)
            out.append((struct, name, tag, ident.group(1) if ident else "-", doc[:150]))
            doc = None
        i += 1
    return out


def input_premises(root):
    src = open(root + "/BeamcProofs/Top/OptimizerInputs.lean").read()
    body = re.search(r"def optimizerInputPremises : List InputPremise := \[(.*?)\n\]", src, re.S)
    if not body:
        fail("optimizerInputPremises not found")
    rows = re.findall(r"⟨(\d+), ``([\w.']+),\s*\"([^\"]*)\"⟩", body.group(1))
    # Every entry names its field with a double backquote, whatever its syntax (anonymous
    # constructor or structure instance): an entry the regex misses fails here.
    if len(rows) != body.group(1).count("``"):
        fail("optimizerInputPremises has an entry the census cannot parse")
    guard = re.search(r"^#guard optimizerInputPremises\.length = (\d+)$", src, re.M)
    if not guard or int(guard.group(1)) != len(rows):
        fail("optimizerInputPremises: parsed %d rows, Lean guard says %s"
             % (len(rows), guard.group(1) if guard else "nothing"))
    if len({r[1] for r in rows}) != len(rows) or len({r[0] for r in rows}) != len(rows):
        fail("optimizerInputPremises lists a field or a row number twice")
    return rows


def effect_ops(root, name="EffectOp"):
    src = open(root + "/BeamcProofs/Top/Obligations.lean").read()
    d = re.search(r"^def %s : .*?\n(.*?)\n  \| _ => False" % name, src, re.S | re.M)
    if not d:
        fail("%s not found in Top/Obligations.lean" % name)
    return re.findall(r"\.(\w+) \.\.", d.group(1))


def encode_opaque_rules(root):
    """Rows of OPAQUE_RULES in scripts/check-verify-extractable.sh (mechanical): the step kinds /
    rules `encode::verify` still checks by calling production code instead of extracted or
    checker-owned definitions, counted per rule (not per module). Columns: id, what, Lean names of
    the opaque functions used, opaque Rust items."""
    path = root.rsplit("/", 1)[0] + "/scripts/check-verify-extractable.sh"
    body = re.search(r"^OPAQUE_RULES=\((.*?)^\)", open(path).read(), re.S | re.M)
    if body is None:
        fail("no OPAQUE_RULES array in %s" % path)
    rows = [r.split("|") for r in re.findall(r'^\s*"([^"]+)"\s*$', body.group(1), re.M)]
    if not rows or any(len(r) != 4 or not r[2].split() for r in rows):
        fail("OPAQUE_RULES rows must be id|what|opaque Lean functions|opaque items")
    return rows


PATCHED = {}


def mach_ops(root):
    types = open(root + "/BeamcCore/Encode/Types.lean").read()
    body = re.search(r"^inductive mach\.MachOp where\n(.*?)\n\n", types, re.S | re.M).group(1)
    ctors = re.findall(r"^\| (\w+)", body, re.M)
    covered = {}
    # Encoded* (Front B V1.2a) are the ops with a block lemma on the extracted emit_op; Frag* is
    # the frozen set of the legacy emit_ops path, used until Encoded* lands.
    # EncodedPatched* (B3 V1.3) are the ops whose block lemma runs on the bytes after the
    # encoder's fixups are patched (the field values `verify_encoded` checks), with the Mach env
    # agreement as the enabling premise. Top's `block` (position-free, `EffPre` only) cannot use
    # them yet, so they are parsed and reported but not counted as covered until V5 generalizes
    # `x86Block` / `a64Block`.
    for isa, path, names, patched in [
            ("x86_64", "/BeamcProofs/Sim/MachToIsa/X86EmitOp.lean", ("EncodedX86", "FragX86"), "EncodedPatchedX86"),
            ("aarch64", "/BeamcProofs/Sim/MachToIsa/A64EmitOp.lean", ("EncodedA64", "FragA64"), "EncodedPatchedA64")]:
        src = open(root + path).read()
        d = None
        for name in names:
            if re.search(r"^def %s\b" % name, src, re.M) is None:
                continue
            d = re.search(r"^def %s : .*?\n(.*?)\n\n" % name, src, re.S | re.M)
            if d is None:
                fail("%s is defined in %s but the census cannot parse it" % (name, path))
            break
        if not d:
            fail("neither %s found in %s" % (" nor ".join(names), path))
        def arms(body):
            found = set()
            for arm in re.findall(r"^  \|(.*?)=>\s*(.*)$", body, re.M):
                if arm[1].strip() == "False":
                    continue
                found.update(re.findall(r"\.(\w+)", arm[0]))
            return found
        names = arms(d.group(1))
        covered[isa] = [c for c in ctors if c in names]
        if re.search(r"^def %s\b" % patched, src, re.M) is not None:
            pd = re.search(r"^def %s : .*?\n(.*?)\n\n" % patched, src, re.S | re.M)
            if pd is None:
                fail("%s is defined in %s but the census cannot parse it" % (patched, path))
            PATCHED[isa] = [c for c in ctors if c in arms(pd.group(1))]
    for isa, path, name in [
            ("x86_64", "/BeamcProofs/Sim/MachToIsa/X86FrameMachEv.lean", "EncodedEvX86"),
            ("aarch64", "/BeamcProofs/Sim/MachToIsa/A64FrameEv.lean", "EncodedEvA64")]:
        src = open(root + path).read()
        d = re.search(r"^def %s : .*?\n(.*?)\n\n" % name, src + "\n\n", re.S | re.M)
        if d is None:
            fail("cannot parse %s in %s" % (name, path))
        found = set()
        for arm in re.findall(r"^  \|(.*?)=>\s*(.*)$", d.group(1), re.M):
            if arm[1].strip() != "False":
                found.update(re.findall(r"\.(\w+)", arm[0]))
        allsrc = "".join(open(root + "/BeamcProofs/Sim/MachToIsa/" + f).read() for f in EV_LEMMA_FILES[isa])
        for c in found:
            for thm in EV_LEMMAS[isa].get(c, ["<none>"]):
                if re.search(r"^theorem %s\b" % re.escape(thm), allsrc, re.M) is None:
                    fail("%s lists %s but its lemma %s is not a theorem in %s" % (name, c, thm, EV_LEMMA_FILES[isa]))
        EV_COVERED[isa] = [c for c in MACH_EVENT_OPS if c in found]
    return ctors, covered


def main(obligations_file):
    src = open(obligations_file).read()
    root = obligations_file.rsplit("/BeamcProofs/", 1)[0]
    census = {g: fields(src, g) for g in ALL}
    flat = [f for g in GROUPS for f in census[g]]
    count = lambda t: [f for f in flat if f[2] == t]
    obl, sub, wit = count("O"), count("G"), count("W")
    deliver = census["BackendSim"]

    print("== Lean census (mechanical) ==")
    print("obligation fields [O]: %d   sub-goals [G]: %d   witnesses [W]: %d   compose deliverables [D]: %d"
          % (len(obl), len(sub), len(wit), len(deliver)))
    for g in GROUPS:
        fs = census[g]
        print("  %-20s [O] %2d  [G] %2d  [W] %2d" % (
            g, sum(f[2] == "O" for f in fs), sum(f[2] == "G" for f in fs), sum(f[2] == "W" for f in fs)))
    for f in obl:
        print("  O %-20s %-18s %-24s %s" % (f[0], f[1], f[3], f[4]))
    for f in sub:
        print("  G %-20s %-18s %-24s %s" % (f[0], f[1], f[3], f[4]))
    for f in deliver:
        print("  D %-20s %-18s %s" % (f[0], f[1], f[4]))
    for f in wit:
        print("  W %-20s %-18s %s" % (f[0], f[1], f[4]))

    ctors, covered = mach_ops(root)
    premises = input_premises(root)
    effect = effect_ops(root)
    env_ops = effect_ops(root, "EnvEffectOp")
    parts = [set(effect), set(env_ops), set(MACH_CONTROL), set(MACH_EVENT_OPS), set(MACH_DATA_NO_EFFECT)]
    if sum(len(x) for x in parts) != len(ctors) or set().union(*parts) != set(ctors):
        fail("MachOp split (EffectOp / EnvEffectOp / control / MachEv / no effOp meaning) is not a partition of %s"
             % " ".join(ctors))
    opaque_rules = encode_opaque_rules(root)

    expanded = {"compose", "driver"} | {f[1] for f in census["OptimizerParts"]}
    plain = [f for f in obl if f[1] not in expanded]
    weighted = {f[1] for f in plain} | {f[1] for f in deliver}
    stale = sorted(set(WEIGHTS) - weighted)
    if stale:
        fail("WEIGHTS names fields that are not counted [O] / [D] fields: %s" % ", ".join(stale))
    weight = lambda name: WEIGHTS.get(name, (1, ""))[0]
    layers = [
        ("top-level [O] fields, weighted (%d fields)" % len(plain), sum(weight(f[1]) for f in plain),
         "fields mechanical, weights from WEIGHTS"),
        ("BACKEND-COMPOSE: [D] deliverables, weighted (%d fields)" % len(deliver),
         sum(weight(f[1]) for f in deliver), "fields mechanical, weights from WEIGHTS"),
        ("BACKEND-COMPOSE: premises not statable on main", len(COMPOSE_PREMISES), "non-mechanical"),
        ("ENCODE: EffectOp ops x ISA without a block lemma (%s)" % ", ".join(
            "%s %d/%d" % (isa, len([o for o in effect if o in c]), len(effect)) for isa, c in covered.items()),
         sum(len([o for o in effect if o not in c]) for c in covered.values()),
         "mechanical (EffectOp from Top/Obligations.lean, lemmas from Encoded* (Frag* before V1.2a))"),
        ("Mach data ops with an env-premise block lemma, not yet taken by Top's block x ISA (%s)" % " ".join(env_ops),
         len(env_ops) * len(covered), "mechanical (EnvEffectOp from Top/Obligations.lean)"),
        ("Mach data ops without an effOp meaning x ISA (%s)" % " ".join(MACH_DATA_NO_EFFECT),
         len(MACH_DATA_NO_EFFECT) * len(covered), "mechanical (constructor partition)"),
        ("MachEv (G1) byte facts: call / runtime / frame ops x ISA without ISA lemmas (%s)" % ", ".join(
            "%s %d/%d" % (isa, len(EV_COVERED.get(isa, [])), len(MACH_EVENT_OPS)) for isa in covered),
         sum(len(MACH_EVENT_OPS) - len(EV_COVERED.get(isa, [])) for isa in covered),
         "mechanical (constructor partition, lemmas from EncodedEv*)"),
        ("ENCODE gaps of the production encoder (branch relaxation, fusion, lemma side conditions)",
         len(ENCODE_GAPS), "non-mechanical"),
        ("optimizer: input premises of proved passes (Top/OptimizerInputs.lean)", len(premises),
         "mechanical"),
        ("optimizer: 7 Route B validators + forward wiring", len(OPTIMIZER_ITEMS), "non-mechanical"),
        ("optimizer: items absorbed by the stage instances (%s)" % ", ".join(OPTIMIZER_ABSORBED),
         len(OPTIMIZER_ABSORBED), "non-mechanical, until K2 / Route B decomposition"),
        ("OPT-EXT: optimizer pass theorems restricted to reference programs", len(OPT_EXT_ITEMS),
         "non-mechanical, rows with file:line"),
        (LIFT_BRIDGE.split(":")[0] + ": caughtCall encoding bridge (next to liftHop)", 1, "non-mechanical"),
        ("DRIVER", len(DRIVER_ITEMS), "non-mechanical"),
        ("SCOPE-VERIFY: validators the conclusion relies on that are off by default", len(SCOPE_VERIFY), "non-mechanical"),
        ("SPEC-MISMATCH: Lean semantics disagrees with production", len(SPEC_MISMATCH), "non-mechanical"),
        ("BOOT-CLOSURE: processes started with a closure value (spawn/1, spawn/3 with a fun)", 1,
         "non-mechanical"),
        ("META removable by extraction", len(META_REMOVABLE), "non-mechanical"),
        ("encode opaque rules: verify_encoded checks by calling production code (owner B2; closes"
         " when the rule becomes a checker-owned sequence or an extraction; consumed by V1.9)",
         len(opaque_rules), "mechanical (OPAQUE_RULES in scripts/check-verify-extractable.sh)"),
    ]
    total = sum(n for _, n, _ in layers)
    fields_total = len(plain) + len(deliver) + len(premises)
    print("\n== Open items, layered (scoreboard) ==")
    print("OPEN TOTAL (weighted, authoritative): %d   FIELDS (Lean fields and rows, mechanical): %d"
          % (total, fields_total))
    print("ASSUMED-DRIVER (driver assertions argued and tested, not proved in Lean): %d   TCB (trusted, permanent): %d"
          % (len(ASSUMED_DRIVER), len(TCB)))
    print("(sub-goals, not counted: %d)" % len(sub))
    for label, n, kind in layers:
        print("  %3d  %-70s [%s]" % (n, label, kind))
    print("\n  top-level [O] fields:")
    for f in plain + deliver:
        big = LARGE.get(f[1])
        w, why = WEIGHTS.get(f[1], (1, ""))
        print("    %-18s %-24s weight %d%s%s" % (f[1], f[3], w, (" (" + why + ")") if why else "",
                                                ("  LARGE: " + big) if big else ""))
    print("  BACKEND-COMPOSE premises:")
    for p in COMPOSE_PREMISES:
        print("    " + p)
    print("  EffectOp ops without a block lemma:")
    for isa, c in covered.items():
        print("    %-8s %s" % (isa, " ".join(x for x in effect if x not in c) or "-"))
    print("  env-premise ops (block lemma enabled by the Mach env agreeing with the image; EncodedPatched*):")
    for isa in covered:
        have = PATCHED.get(isa, [])
        print("    %-8s with lemma: %s; without: %s" % (isa, " ".join(o for o in env_ops if o in have) or "-",
              " ".join(o for o in env_ops if o not in have) or "-"))
    print("  data ops without an effOp meaning (per ISA): " + " ".join(MACH_DATA_NO_EFFECT))
    for isa in covered:
        print("  MachEv byte facts %-8s with lemma: %s; without: %s" % (isa,
              " ".join(EV_COVERED.get(isa, [])) or "-",
              " ".join(o for o in MACH_EVENT_OPS if o not in EV_COVERED.get(isa, [])) or "-"))
    print("  ENCODE gaps:")
    for p in ENCODE_GAPS:
        print("    " + p)
    print("  optimizer input premises (Top/OptimizerInputs.lean):")
    for row, name, subject in premises:
        print("    row %-3s %-70s %s" % (row, name, subject))
    print("  optimizer items:")
    for p in OPTIMIZER_ITEMS:
        print("    " + p)
    print("  OPT-EXT rows:")
    for name, kind, where in OPT_EXT_ITEMS:
        print("    %-46s [%s] %s" % (name, kind, where))
    print("  " + LIFT_BRIDGE)
    print("  DRIVER items:")
    for p in DRIVER_ITEMS:
        print("    " + p)
    print("  SCOPE-VERIFY items:")
    for p in SCOPE_VERIFY:
        print("    " + p)
    print("  SPEC-MISMATCH items:")
    for p in SPEC_MISMATCH:
        print("    " + p)
    print("  encode opaque rules (verify_encoded):")
    for rid, what, funs, items in opaque_rules:
        print("    %-18s %s: %s  [%s]" % (rid, what, funs, items))
    print("  META removable:")
    for i, d in META_REMOVABLE:
        print("    %-20s %s" % (i, d))
    print("\n== ASSUMED-DRIVER (driver code not extracted; argued and tested, not proved; not counted) ==")
    for i, d, need in ASSUMED_DRIVER:
        print("  %-20s %s\n  %-20s to prove: %s" % (i, d, "", need))
    print("\n== TCB (trusted, permanent, not counted) ==")
    for i, d in TCB:
        print("  %-20s %s" % (i, d))

    print("\nreference only: OptimizerStaticRoute.refines (proved) is the default optimizer chain; its"
          " premises are false whenever one of eight passes changes reachable code.")


if __name__ == "__main__":
    main(sys.argv[1])
