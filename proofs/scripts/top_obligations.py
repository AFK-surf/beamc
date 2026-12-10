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
import os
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
    "GC at terminators (P1, before F1): GcPoint covers only instructions (InstrPoint asks k < instrs.length); a tail call to a builtin (TailCallBif) enters the runtime with its frame already popped, so with a saved caller below, that caller's roots must be covered at such a state too (vacuous on F0: no saved caller)",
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
# Split out of liftHop (L2-L4); Front C does not count it again when decomposing liftHop.
# L4b: the lift-side counterpart of the F groups of SCOPE-FRAGMENT that have landed in the reference.
LIFT_L4B = "LIFT-L4B (owner: Front C; split from liftHop L4): for each landed F group (F3 floats, F4 set_tuple_element / get_record_field / put_record incl. {M,N} creation of another module's record, F5 bits), the lift output of that source instruction refines the reference step (LiftReverse.Coverage sites under LIFT-COVER-NEW, then the per-row simulation); for 189 / 191 it is proved against the lifter after #1001 (RC), whose RecordRef::Local / External matches the reference's RecordRef; the lifter on main before #1001 maps both to one RecordRef and skips the exported check"
LIFT_COVER_NEW = "LIFT-COVER-NEW: source instructions newly modelled by the reference semantics (F3 96-102, F4 67/191 and 189's {M,N} creation of another module's record (createRecord, resolved by projectModules), F5 118/133/138-143) have no continuing or stop sites in LiftReverse.Coverage (owner: Front C; split from liftHop L2-L4)"


# Layer 4: DRIVER expanded (non-mechanical).
DRIVER_ITEMS = [
    "verify_object_tables (B2 V1.7d): decode the final sections and compare with the image",
    "DRIVER-ENTRY-GLUE (B2): for an executable the driver changes the core image after compile_program and before writing the object: append_entry_glue_with_bundle adds the entry stub, descriptor rewrites and the BundleDesc (.text, rodata, symbols) and prune_executable_symbols drops symbols; a plain object skips both (byte-equality test). Today's checks compare against the program after the glue, so they show the writer is faithful, not that the glue left the validated image alone. B2's V1.7d-b makes verify_object_tables take the validated image and check that the glue only appends (the image's .text a prefix of the object's, symbol offsets, stack-map / pcln rows and relocations unchanged; pruning a needed symbol fails closed); this row then becomes META-ENTRY-GLUE, the glue's own content (entry stub and its call into entry_xentry, descriptor flag rewrites, BundleDesc, the added blocks and symbols), a runtime convention with no specification in core",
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
# Production is encode_function, not emit_op alone: CallRt is emitted as a CallFunc to its native
# thunk (native::runtime_call), so its lemmas are the CallFunc ones; GrowStack goes to a shared
# setup stub, and its lemmas follow that path (V1.6b: X86GrowSite / X86GrowMachEv / A64GrowMachEv).
EV_COVERED = {}
# Each EncodedEv* arm must name an op listed here, and every listed theorem must exist.
EV_LEMMA_FILES = {
    "x86_64": ["X86Frame.lean", "X86FrameEmit.lean", "X86FrameMachEv.lean", "Trap.lean",
               "X86CallEmit.lean", "X86Call.lean", "X86CallMachEv.lean", "X86BlockSym.lean",
               "RetTrapMachEv.lean", "X86GrowSite.lean", "X86GrowMachEv.lean"],
    "aarch64": ["A64FrameCore.lean", "A64Frame.lean", "A64Grow.lean", "Trap.lean", "A64FrameEv.lean",
                "A64Call.lean", "A64CallEv.lean", "A64BlockSym.lean", "RetTrapMachEv.lean",
                "A64GrowMachEv.lean"],
}
EV_LEMMAS = {
    "x86_64": {"FrameEnter": ["x86_emit_frameEnter", "x86_frameEnter_run", "x86_frameEnter_machEv"],
               "FrameExit": ["x86_emit_frameExit", "x86_frameExit_run", "x86_frameExit_machEv"],
               "CallFunc": ["x86_emit_callFunc", "x86_callFunc_run", "x86_callFunc_machEv"],
               "CallInd": ["x86_emit_callInd", "x86_callInd_run", "x86_callInd_machEv"],
               "TailJmpFunc": ["x86_emit_tailJmpFunc", "x86_tailJmpFunc_run", "x86_tailJmpFunc_machEv"],
               "TailJmpInd": ["x86_emit_tailJmpInd", "x86_tailJmpInd_run", "x86_tailJmpInd_machEv"],
               "CallRt": ["x86_emit_callFunc", "x86_callFunc_run", "x86_callFunc_machEv"],
               "Ret": ["x86_emit_ret", "x86_ret_run", "x86_ret_machEv", "x86_retTop_machEv", "x86_xret_machEv"],
               "Trap": ["x86_emit_trap", "ud2_no_step", "x86_trap_machEv"],
               "GrowStack": ["x86_grow_site_run", "x86_grow_resume", "x86_growStack_rowSat",
                             "x86_growStack_machEv", "x86GrowThunk_consistent"]},
    "aarch64": {"FrameEnter": ["a64_emit_frameEnter", "a64_emit_frameEnter_machEv"],
                "FrameExit": ["a64_emit_frameExit", "a64_emit_frameExit_machEv"],
                "CallFunc": ["a64_emit_callFunc", "a64_bl_run", "a64_callFunc_machEv"],
                "CallInd": ["a64_emit_callInd", "a64_blr_run", "a64_callInd_machEv"],
                "TailJmpFunc": ["a64_emit_tailJmpFunc", "a64_b_run", "a64_tailJmpFunc_machEv"],
                "TailJmpInd": ["a64_emit_tailJmpInd", "a64_tailJmpInd_run", "a64_tailJmpInd_machEv"],
                "CallRt": ["a64_emit_callFunc", "a64_bl_run", "a64_callFunc_machEv"],
                "Ret": ["a64_emit_ret", "a64_ret_machEv", "a64_retTop_machEv", "a64_xret_machEv"],
                "Trap": ["a64_emit_trap", "brk0_no_step", "a64_trap_machEv"],
                "GrowStack": ["a64_grow_resume", "a64_growStack_rowSat", "a64_growStack_machEv",
                              "a64GrowThunk_consistent"]},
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
    "ENC-X86-SIDE (Front B): side conditions of the x86 straight-op lemmas (emitter buffer bound, the register ranges and side conditions of each Encoded* branch, including LoadIdx index != rsp: i.val != 4, since SIB index 100 without REX.X means no index; the selector today uses only s0 = r10 there, mach.rs LoadIdx selection) shown for every op the selector emits; and of the V1.4 frame lemmas: frame != 0 and 8 * |saved CSRs| <= frame are proved for the frames the extracted mach::frame_size_for_csr computes from content + 80 <= U32.max (x86FrameOk_production, R10 on the production function); what is left is frame < 2^31 (MAX_FRAME_BYTES), saved_csr_mask < 8 and content + 80 <= U32.max (content is built with saturating_add, mach.rs:10395), from the selector, and that the FrameEnter / FrameExit operand is this result (finish_frame_ops)",
    "ENC-A64-SIDE (Front B): side conditions of the A64 straight-op lemmas (the hnf no-fusion premise, FragA64 register ranges) shown for every op the selector emits; and of the V1.4 frame lemmas: A64FrameOk (frame % 16 = 0, i.e. SP stays 16-aligned for the SP-based STP/LDP, 8 * (|saved| + 1) <= frame <= 32768) is proved for the frames the extracted mach::frame_size_for_csr computes below 32768 from content + 80 <= U32.max (a64FrameOk_production, with count_ones = |selCsrs| for a 7-bit mask: a64_count_ones); what is left is frame <= 32768 (MAX_FRAME_BYTES), saved_csr_mask < 128 and content + 80 <= U32.max (content is built with saturating_add, mach.rs:10395), from the selector, and that the FrameEnter / FrameExit operand is this result (finish_frame_ops)",
    "EV-BRIDGE (Front B + V2; marker only: covers 5 ops x 2 ISAs = 10 bridges (FrameEnter, FrameExit, Ret, GrowStack, Trap on x86-64 and AArch64), counted in the simulates weight): all 10 are proved: FrameEnter / FrameExit (x86_frameEnter_machEv, x86_frameExit_machEv, a64_emit_frameEnter_machEv, a64_emit_frameExit_machEv), Ret (x86_ret_machEv, a64_ret_machEv: RetPost at the ISA address raOf arch m, which the ret edge requires to be prog.retAddr fr.func fr.retOp; on AArch64 the caller's constants are flagless, as RegsRel requires; as for the call ops, no theorem yet builds the MachEvStep.ret edge itself from the layout witness; retTop / xret / xretTop: x86_retTop_machEv, x86_xret_machEv, a64_retTop_machEv, a64_xret_machEv, the beamc_xret trampoline itself being R-RT-XENTRY), Trap (x86_trap_machEv, a64_trap_machEv: the trap edge to .fault, and no ISA step at ud2 / brk #0) and GrowStack (x86_growStack_machEv, a64_growStack_machEv: the MachEvStep.rtCall edge with the .grow row, RowSat proved, not assumed, on the production path: x86 setup-site call -> shared stub mov r10, frame; jmp -> thunk; AArch64 mov x10, x30; bl -> shared stub mov x9, frame; b -> thunk; premises: the site / stub bytes (ENC-STUB-BYTES; on AArch64 the stub's effect A64GrowStub is assumed, not derived from its bytes), the R-GROW thunk contract X86GrowThunk / A64GrowThunk (META-RT, not instantiated: beamrt naked_asm; consistency witnesses x86GrowThunk_consistent / a64GrowThunk_consistent), Separated, CallSiteOk's SP bounds and alignment, on x86-64 stackLo + 8 <= SP (the return-address slot lies in the process stack; true at a GrowStack site, entry SP >= stack_limit - 8, not yet derived), real ctx words apart from stack_limit / saved_sp (hapart, true by the offset_of! layout, not yet derived from AbiOk), runtime-owned memory separated (R-RT-SEPARATED); only the returning case is bridged: the system_limit exit (MachEv.StackExit) has no ISA bridge). The call / tail ops are bridged to CallPost / TailPost as well (V1.5: x86_callFunc_machEv, x86_callInd_machEv, a64_callInd_machEv, ...), under layout premises the layout witness (B2 V1.9) must supply: the return address is Prog.retAddr (hra) and the rel32 / imm26 target or the target register is the callee's funcAt entry (hent / htgt / hentry); no theorem yet builds the MachEvStep edge from them. CallRt: production emits a CallFunc to its native thunk (native::runtime_call), so its bytes are the CallFunc ones (x86_callFunc_machEv / a64_callFunc_machEv up to the thunk entry; setup sites that fold argument moves into a stub are B2's sites row); the runtime call itself is the trusted rtCall row",
    "ENC-STUB-BYTES (Front B + B2): op cases production encodes through a stub, a setup site or a paired instruction instead of emit_op's own arm (Front B's R11 audit): AArch64 FrameEnter with frame 16 and no CSRs (a64_pairs stp xzr, lr); FrameExit followed by Ret through the FrameExitRet stub (x86: frame >= 128 or CSRs; AArch64: frame > 16 or CSRs) or the 16/0 ldp pair, and the Propagate stubs; the ret / ud2 inside those stubs; Trap after a table dispatch; TailJmpInd of a table dispatch (emit_switch_table, B3 SWITCH-TABLE); CallRt merged into a setup site (Yield, Prim, BifCmp, MakeFun, RecvWait, BsMatch, cold Yield / GcAlloc); GrowStack (x86 setup site, AArch64 shared stub; V1.6b). The MachEv byte-fact rows of these ops count only their direct emit_op path (EVIDENCE on-path); these cases stay open here. Straight ops have the same split (only their direct emit_op path is an ENCODE row with on-path): x86 emit_mem_pair fusions (MovRI+Store, Load+CmpRI, AluRI / AluRR / CmpRR / MovRR forms), cold_copies frame-slot copies and setup-site argument moves, and AArch64 a64_pairs ldp / stp and fused forms; where B2's opaque rows a64-pair / sites already cover a case it is counted there, not here. F0 instance (Front B): module_info/0's four x86-64 site steps (CmpRI r0 0 as test rax,rax; MovRI rsi + CallFunc; MovRR rdi r15 + CallRt Yield; MovRI r0 19 + FrameExit 8 + Ret) have ISA run lemmas on their bytes as the encoder emits them for that object (Sim/MachToIsa/F0SiteWitness: f0_x86_cmp_site, f0_x86_callImm_site, f0_x86_yield_site, f0_x86_return_site); the bytes are premises still to be read off objF0.text, and nothing here proves the encoder emits them in general, so the row stays open",
]
# Owners of the optimizer input premise rows: K2's per-pass preservation line
# shrinks; rows on Route B's path move to Front K; rows with no work in flight are orphans.
INPUT_OWNERS = {
    "1": "Front K (Route B validator + verify_code(g) in the wrapper)",
    "8": "Front K (Route B validator + verify_code(g))",
    "12": "Front K (Route B validator + verify_code(g))",
    "16": "Front K (Route B validator + verify_code(g))",
    "6": "orphan (bsm hoist); closing it by tco_preserves needs SizeOK of the tco output, which has no runtime source since #912 was reverted",
    "9": "orphan (sroa_phis output)",
}
# SCOPE-FRAGMENT: one row per field of Top/Fragment.lean's InFragment (read mechanically); the
# owner, the closing PR, as the lines reported them. A field without
# an entry here fails the census.
SCOPE_FRAGMENT_OWNERS = {
    "frame": "F1 frame (13, 136, 172; allocate_zero 14 / allocate_heap_zero 15 are obsolete and refused by beam::validate since #1063, and the lemma that a refused module has no CompileSpec belongs to E1's compile_program Ok => LoaderShape, open until then): reference semantics in #1051; LoaderShape => GroupLowers proved (Top/LoaderShape.lean shape_lowers); closes with compile_program Ok => LoaderShape (E1, 12-11 03:00 UTC)",
    "typeTests": "F2 type tests: reference semantics in #1051; LoaderShape => GroupLowers proved (shape_lowers; 159 with arity 0 and 186/187/190 with a literal operand are outside LoaderShape, as the OTP 29.1.2 loader or validator does not accept them); closes with compile_program Ok => LoaderShape (E1, 12-11 03:00 UTC)",
    "floats": "F3 floats incl. FReg (96-102): reference semantics modelled by F-B #1050 (lift coverage: LIFT-COVER-NEW); 94/95 are refused by the OTP 29 loader, a faithful refusal outside this row",
    "tupleRecord": "F4 set_tuple_element / get_record_field: reference semantics modelled by F-B #1050 (lift coverage: LIFT-COVER-NEW)",
    "bits": "F5 bit syntax (118, 133, 138-143): reference semantics modelled by F-B #1050 (lift coverage: LIFT-COVER-NEW); UTF segment construction in bs_create_bin and the obsolete bs_put_utf* / bs_utf*_size stay refused",
    "timeout": "F6 timeout: reference semantics in #1051; LoaderShape => GroupLowers proved (shape_lowers); closes with compile_program Ok => LoaderShape (E1, 12-11 03:00 UTC)",
    "metadata": "F7 nif_start / on_load: F-A PR-3",
    "testHeap": "S1 test_heap with an allocation list: reference semantics in #1051; LoaderShape => GroupLowers proved (shape_lowers); closes with compile_program Ok => LoaderShape (E1, 12-11 03:00 UTC)",
    "startMatch": "S2 bs_start_match4 fail atom resume: reference semantics modelled by F-B #1050",
    "bitFlags": "S3 flags: native modelled by F-B #1050; flag bits outside {2, 4, 16} and improper flag lists are not modelled",
    "createBin": "S4 bs_create_bin integer unit / literal all / system_limit: reference semantics modelled by F-B #1050",
    "bsMatch": "S5 bs_match =:= value >= 2^width: F-B proposes a faithful refusal (the OTP loader merges adjacent =:=, erlc does not produce it); stays counted until the lead rules",
    "putRecord": "S6 put_record 189: reference semantics modelled (updates, local creation, {M,N} creation incl. another module's record resolved against the whole program in projectModules: F-B #1050, #1112); open: LoaderShape => GroupLowers 189 (owner: F-B, 12-11 06:00 UTC); lift sites under LIFT-COVER-NEW / L4b",
    "fieldLists": "S7 odd-length field lists: unowned",
    "atomsUnique": "U1 atom names distinct: E1 relaxes the reference (OTP accepts duplicates), after this PR",
    "exportsUnique": "U2 export keys distinct: beamc rejects at encode, invisible in Lean; pending the lead",
    "funIndexUnique": "U3 FunT index distinct: beamc and OTP differ; pending the lead",
    "funLabelUnique": "U4 FunT label distinct: compiler fail-closed check (R1), unscheduled",
    "recordsUnique": "U5 record and field names distinct: beamc and OTP differ; pending the lead",
}
# Scope: the conclusion covers the certified build only (Top.lean, "The certified build"): validators
# and checkers on, no caches, optimizer in proof mode, all set by one mode of compile_program. One
# row per switch of that mode the default build does not set; per validator: one row per
# translation validator the conclusion relies on that does not run in a default
# build. The conclusion covers only builds in which it ran. A row is deleted when the
# validator is on by default and covers the cache path; it goes on by default once its cost is
# within budget (cold build <= 7 %) or the project owner decides so. Same class, to be added when they
# land if off by default: Route B (an off-by-default validation beyond --strict-opt-verify's
# keep-input fallback, which is inside the theorem) and V2 verify_selection.
SCOPE_VERIFY = [
    "SCOPE-PROOFMODE (scope choice, certified build): the certified build does not run the optimizer (compile_program_with hands the lifter output to lower_rt, OptimizeStep in Top/Pipeline.lean); a build that runs an optimizer pass is outside the conclusion. A pass comes back into the certified build only with a hop stated on programExt; closes when every pass the default build runs is back. The optimizer layers it removed are counted apart as DEFAULT-BUILD (not progress: they come back with the passes)",
    "SCOPE-NOCACHE (scope choice, certified build): no build cache is read or written (the --cache-dir store: IRC regalloc witnesses, whole-program and pre-tree-shake objects, the link cache; v3_cache; backend_cache; the Wasm module store); a build that uses a cache hit is outside the conclusion. Closes when the default build uses no cache, or when caches are brought back into the theorem; then the items this scope choice removed come back unchanged: TCB-COMPILER-ID, TCB-CACHE-DIR, TCB-SHA256, the assertions META-V3-SER, META-V3-RUNNER, META-V3-BIND and the DRIVER cache-key argument (a cached regalloc witness may stay inside if its O(N) check is stated)",
    "SCOPE-VERIFY-LINEAR (V2): mach_verify::linear is off by default (BEAMC_LINEAR_CHECK=report|on|strict). The certified build (Top.lean) assumes it runs in strict mode, but the driver's --certified does not run it yet (it refuses BEAMC_LINEAR_CHECK). It accepts about 4% of functions (F0 fragment: OTP 29 x86_64 4,286 of 102,646 whole-program, 4,254 per-module; 2,640 of them module_info/0,1, the rest trivial). In on mode functions outside the fragment are not checked and still compiled; strict rejects them; so the conclusion covers F0 functions only. Closes when --certified runs it in strict mode and its coverage is enough to turn it on in the default build",
    "SCOPE-VERIFY-F0-BUILTINS (V2): the linear checker's builtin list (mach_verify::linear::F0_BUILTINS) and Lean's f0Builtins (Spec/F0Builtins.lean) are two copies until the mach_verify extraction slice lands, kept equal by a name-by-name test; closes when the slice is merged",
    "VERIFY-LINEAR-ROWS (V2): the F0 template lemmas (Sim/F0) take the linear checker's verdict as hand-written Lean mirrors of mach_verify::linear (table.rs): Cert.WellFormed (Sim/F0/CertWF.lean) and each *RowOk (SilentRowOk, ReturnRowOk, JumpRowOk, RaiseRowOk, TailMfaRowOk, RedsRowOk, RedsColdOk, EntryBodyOk, ProbeOk); nothing yet proves that the extracted linear_check accepting implies them. Closes with the mach_verify extraction slice plus the theorem extracted linear_check accepts => Cert.WellFormed and each *RowOk (target 12-12 18:00 UTC)",
    "SCOPE-VERIFY-ENCODED (B2): verify_encoded (V1.7a) is off by default (--verify-encoded / BEAMC_VERIFY_ENCODED=1; README R-CACHE-0)",
]
# Fail-stop model gaps (non-mechanical): where the fail-stop clause of the conclusion (EventABI.failStopAt)
# says less than it seems to, or more than the runtime does.
FAILSTOP_GAPS = [
    "FAILSTOP-SCOPE (V5 with V2, one definition with MachEv's Halts): the conclusion allows a native run to stop at any fail-stop state, and nothing bounds when compiled code reaches one: a binary that calls the runtime's fatal exit at entry satisfies the theorem, and so does one that compiles a tail call as a non-tail call (the stack grows until memory runs out) or asks gc_alloc for an absurd number of words. Close by (a) a quantitative bound on every resource request, relative to the related source state (live data plus a constant per instruction, stack depth a function of the source call depth), or the conditional form 'with resources >= R(source) no fail-stop happens'; and (b) failStopAt holding only at a runtime call whose ABI preconditions hold (argument registers, heap_top alignment), so that progress cannot be met there when the ordinary gcAt / bifAt edge does not exist",
    "FAILSTOP-HANG (RC): the model says the instance ends at every fail-stop state, and since #1025 a panic hook ends the instance before unwinding on every target and Rust-native processes no longer exit through unwinding; what is left is the fail-stop line on stderr, written only when poll reports the descriptor writable: if a pipe fills between poll and write, or a flow-controlled tty cannot take the whole line, write can wait and the instance hangs instead of ending. Closes with a write that cannot block (O_NONBLOCK, or dropping the line). Since #1035 every runtime archive the driver links is built with the runtime profile (panic = abort on every target; the driver refuses a release archive without it), so no linked runtime unwinds; debug and test archives still unwind, but the panic hook ends the instance first",
]
# Spec / production mismatches found by the lines (non-mechanical): the Lean semantics disagrees
# with what production does; each closes by changing the spec or by an invariant every pass keeps.
SPEC_MISMATCH = [
    "BOOL-REP-COND (Front C): a Term-typed branch condition is stuck in the spec (FullSsaSpec execTerm .condBr reads only .bool), while production compares it with ATOM_TRUE (mach.rs emit_branch_test). S-BOOLREP (#1110) boxes every Boolean producer's Term result, so a Term-typed condition now reaches condBr as an atom and is stuck there. The stuck cases are excluded by SafeFrom, so the theorem is weaker there (not wrong); the lifter's conditions are Bool-typed. Closing route: Front K's wf batch 3 rule 'a Branch condition is Bool-typed' with K2's RegsTyped (a Bool register holds a raw .bool) makes a Term condition unreachable; Front C closes the row by that lemma within 2 hours of both landing (no spec change to condBr)",
    "TYPETEST-OPERAND (Front C, opened 2026-12-10): FullPrim TypeTest.check is stuck on an operand that is not a term (typeTestOperand: matchCtx, rawStacktrace, raw .i64 / .f64 / .bool), as beam_validator rejects a type test of a match context, while LiftGuard TypeGuard.test, ExtPrim.isAtom / isTuple / isMap / isCons / isNil and Prim.isFloat answer false there, and the term consumers (exactEq, compareTerm, the ExtPrim tests) give a result on raw register values. Closing route: Front K's wf batch 3 rule 'a TypeTest operand is Term-typed' with K2's RegsTyped (ReprOf .Term tightened to TermShape) excludes raw register values from every type test and term consumer; it does not exclude a Term-typed match context or raw stacktrace (TermShape admits them), so Front C still makes TypeGuard.test / ExtPrim.is* / Prim.isFloat stuck on those (typeTestOperand), by 2026-12-11 12:00 UTC",
]
# The source semantics' own gaps, counted from the spec (mechanical): `.malformed` results make a
# step stuck, and SafeFrom excludes stuck runs as undefined behavior, so a place where the spec is
# merely unwritten makes the theorem easier. Front C / P1 split them into .undefined (OTP leaves it
# undefined; stays) and .unmodeled (counted, closes by writing the spec); until then all count as
# one row. The number shown is only the textual occurrences of `.malformed` in every Spec/*.lean
# file: it also counts the constructor declaration, branches that only pass it on, predicates and
# comments, and it misses places that return `.stuck` directly (for example LiftGuard's
# missingClosure, FullBeamSpec's decode branches). Producing sites are counted once the split
# gives them a constructor of their own (`.unmodeled`).
SPEC_MALFORMED_DIR = "Spec"
# Known spec / OTP disagreements recorded by SpecFuzz (mechanical: one row per discrepancy class of
# proofs/SpecFuzz/corpus/known.tsv; owner F-B; a row closes when its class has no case left there).
KNOWN_TSV = "SpecFuzz/corpus/known.tsv"
# Further known-disagreement files of the same corpus directory (known*.tsv besides known.tsv, for
# example the module-level differential): tab-separated, the discrepancy class in the last column;
# each class is one SPEC-OTP row, labelled with its file.
# Classes found by a differential whose known file has not landed yet (one row each, by hand; a
# row moves to its file's mechanical count when the file lands).
SPEC_OTP_PENDING = [
]
# Outside the theorem: compiler output not in Image (owner open).
IMAGE_DATA = "IMAGE-DATA (owner to be named): Image has text, stackMap, redsSites and the export entries (Top/Pipeline.lean), and DriverAgrees compares only those; the literal pool, atom table, FunT and prim descriptors are compiler output outside the theorem, today absorbed by META-LOAD. Close by extending Image to every data section the loader reads and stating them in DriverAgrees / the encode obligations"
RT_RECVWAIT = "RT-RECVWAIT (V2, R-RT-RecvWait): the native wait for a message is a runtime call with no EventEdge of its own; that it agrees with runtime.wait (message arrival while waiting) is assumed, not stated. Close by fixing its ABI and adding the edge plus a NativeModel.Coherent clause"
# Spine vs leaf (reporting only): the items every end-to-end instance needs, whatever the program.
# Evidence of proved rows (R10 / R11). The scoreboard counts what is still open; a row leaves it when
# a lemma with its name exists. That says nothing about whether the lemma is about anything: its
# premises may be unsatisfiable (R10) or the function / branch it is about may not be on the
# production path (R11). For every proved row (below) and every spine row, EVIDENCE records
#   witnessed: the name of a Lean theorem instantiating the lemma's premises on an object taken from
#              a real compilation (or a `decide` / `rfl` evaluation), or None;
#   on-path:   the call chain from compile_program_certified to the function / branch, as
#              "path:line -> path:line -> ...", or None.
# The script checks mechanically that a witness is a `theorem` in proofs/ and that every file:line of
# a chain exists; it cannot check that the chain is the right one, which the owner's R11 report says.
# Keys: "ENCODE <isa> <op>", "ENCODE-ENV <isa> <op>", "MACHEV <isa> <op>", "FIELD <name>" (proved
# top-level field), "SPINE <name>" (open spine item). A missing key counts as (None, None).
EVIDENCE = {
    # GrowStack (Front B V1.6b): the production setup site (x86) / shared stub (AArch64), not emit_op's arm.
    "MACHEV x86_64 GrowStack": (None, "crates/beamc-core/src/lib.rs:157 -> crates/beamc-core/src/lib.rs:129 -> crates/beamc-core/src/encode/mod.rs:147 -> crates/beamc-core/src/encode/mod.rs:163 -> crates/beamc-core/src/encode/x86_64.rs:1579 -> crates/beamc-core/src/encode/x86_64.rs:1045 -> crates/beamc-core/src/encode/native/cold_copies.rs:146 -> crates/beamc-core/src/encode/native/cold_copies.rs:216 -> crates/beamc-core/src/encode/native/x64_setup.rs:147 -> crates/beamc-core/src/encode/native/setup.rs:347 -> crates/beamc-core/src/encode/native/x64_setup.rs:64"),
    "MACHEV aarch64 GrowStack": (None, "crates/beamc-core/src/lib.rs:157 -> crates/beamc-core/src/lib.rs:129 -> crates/beamc-core/src/encode/mod.rs:147 -> crates/beamc-core/src/encode/mod.rs:164 -> crates/beamc-core/src/encode/aarch64.rs:1861 -> crates/beamc-core/src/encode/aarch64.rs:1317 -> crates/beamc-core/src/encode/native/a64_setup.rs:204"),
    # ENCODE-ENV ops (B3's R11 audit; FloatNeg by V5 from the source). PrimDesc is encoded through
    # emit_primitive_id, not emit_op's arm. Witnesses (MState.divDefined etc. on a real compiled op) pending.
    "ENCODE-ENV x86_64 DivRem": (None, "crates/beamc-core/src/lib.rs:157 -> crates/beamc-core/src/lib.rs:129 -> crates/beamc-core/src/encode/mod.rs:147 -> crates/beamc-core/src/encode/mod.rs:163 -> crates/beamc-core/src/encode/x86_64.rs:1579 -> crates/beamc-core/src/encode/x86_64.rs:1097 -> crates/beamc-core/src/encode/x86_64.rs:599"),
    "ENCODE-ENV x86_64 LeaSym": (None, "crates/beamc-core/src/lib.rs:157 -> crates/beamc-core/src/lib.rs:129 -> crates/beamc-core/src/encode/mod.rs:147 -> crates/beamc-core/src/encode/mod.rs:163 -> crates/beamc-core/src/encode/x86_64.rs:1579 -> crates/beamc-core/src/encode/x86_64.rs:1097 -> crates/beamc-core/src/encode/x86_64.rs:698"),
    "ENCODE-ENV x86_64 PrimDesc": (None, "crates/beamc-core/src/lib.rs:157 -> crates/beamc-core/src/lib.rs:129 -> crates/beamc-core/src/encode/mod.rs:147 -> crates/beamc-core/src/encode/mod.rs:163 -> crates/beamc-core/src/encode/x86_64.rs:1579 -> crates/beamc-core/src/encode/x86_64.rs:1049 -> crates/beamc-core/src/encode/x86_64.rs:798"),
    "ENCODE-ENV x86_64 FloatNeg": (None, "crates/beamc-core/src/lib.rs:157 -> crates/beamc-core/src/lib.rs:129 -> crates/beamc-core/src/encode/mod.rs:147 -> crates/beamc-core/src/encode/mod.rs:163 -> crates/beamc-core/src/encode/x86_64.rs:1579 -> crates/beamc-core/src/encode/x86_64.rs:1097 -> crates/beamc-core/src/encode/x86_64.rs:732"),
    "ENCODE-ENV aarch64 DivRem": (None, "crates/beamc-core/src/lib.rs:157 -> crates/beamc-core/src/lib.rs:129 -> crates/beamc-core/src/encode/mod.rs:147 -> crates/beamc-core/src/encode/mod.rs:164 -> crates/beamc-core/src/encode/aarch64.rs:1861 -> crates/beamc-core/src/encode/aarch64.rs:1404 -> crates/beamc-core/src/encode/aarch64.rs:895"),
    "ENCODE-ENV aarch64 LeaSym": (None, "crates/beamc-core/src/lib.rs:157 -> crates/beamc-core/src/lib.rs:129 -> crates/beamc-core/src/encode/mod.rs:147 -> crates/beamc-core/src/encode/mod.rs:164 -> crates/beamc-core/src/encode/aarch64.rs:1861 -> crates/beamc-core/src/encode/aarch64.rs:1404 -> crates/beamc-core/src/encode/aarch64.rs:1019"),
    "ENCODE-ENV aarch64 PrimDesc": (None, "crates/beamc-core/src/lib.rs:157 -> crates/beamc-core/src/lib.rs:129 -> crates/beamc-core/src/encode/mod.rs:147 -> crates/beamc-core/src/encode/mod.rs:164 -> crates/beamc-core/src/encode/aarch64.rs:1861 -> crates/beamc-core/src/encode/aarch64.rs:1342 -> crates/beamc-core/src/encode/aarch64.rs:1117"),
    "ENCODE-ENV aarch64 FloatNeg": (None, "crates/beamc-core/src/lib.rs:157 -> crates/beamc-core/src/lib.rs:129 -> crates/beamc-core/src/encode/mod.rs:147 -> crates/beamc-core/src/encode/mod.rs:164 -> crates/beamc-core/src/encode/aarch64.rs:1861 -> crates/beamc-core/src/encode/aarch64.rs:1404 -> crates/beamc-core/src/encode/aarch64.rs:1047"),
    # ENCODE straight ops (V5, from the source): compile_program_certified -> compile_program_with ->
    # encode_program -> encode_witness -> encode_function's default arm -> emit_op's arm for the op.
    # Witnesses (real compiled ops satisfying the Encoded* premises) are Front B's to supply.
    "ENCODE x86_64 MovRR": (None, "crates/beamc-core/src/lib.rs:157 -> crates/beamc-core/src/lib.rs:129 -> crates/beamc-core/src/encode/mod.rs:147 -> crates/beamc-core/src/encode/mod.rs:163 -> crates/beamc-core/src/encode/x86_64.rs:1579 -> crates/beamc-core/src/encode/x86_64.rs:1097 -> crates/beamc-core/src/encode/x86_64.rs:565"),
    "ENCODE x86_64 MovRI": (None, "crates/beamc-core/src/lib.rs:157 -> crates/beamc-core/src/lib.rs:129 -> crates/beamc-core/src/encode/mod.rs:147 -> crates/beamc-core/src/encode/mod.rs:163 -> crates/beamc-core/src/encode/x86_64.rs:1579 -> crates/beamc-core/src/encode/x86_64.rs:1097 -> crates/beamc-core/src/encode/x86_64.rs:566"),
    "ENCODE x86_64 Load": (None, "crates/beamc-core/src/lib.rs:157 -> crates/beamc-core/src/lib.rs:129 -> crates/beamc-core/src/encode/mod.rs:147 -> crates/beamc-core/src/encode/mod.rs:163 -> crates/beamc-core/src/encode/x86_64.rs:1579 -> crates/beamc-core/src/encode/x86_64.rs:1097 -> crates/beamc-core/src/encode/x86_64.rs:567"),
    "ENCODE x86_64 Store": (None, "crates/beamc-core/src/lib.rs:157 -> crates/beamc-core/src/lib.rs:129 -> crates/beamc-core/src/encode/mod.rs:147 -> crates/beamc-core/src/encode/mod.rs:163 -> crates/beamc-core/src/encode/x86_64.rs:1579 -> crates/beamc-core/src/encode/x86_64.rs:1097 -> crates/beamc-core/src/encode/x86_64.rs:574"),
    "ENCODE x86_64 Lea": (None, "crates/beamc-core/src/lib.rs:157 -> crates/beamc-core/src/lib.rs:129 -> crates/beamc-core/src/encode/mod.rs:147 -> crates/beamc-core/src/encode/mod.rs:163 -> crates/beamc-core/src/encode/x86_64.rs:1579 -> crates/beamc-core/src/encode/x86_64.rs:1097 -> crates/beamc-core/src/encode/x86_64.rs:581"),
    "ENCODE x86_64 AluRR": (None, "crates/beamc-core/src/lib.rs:157 -> crates/beamc-core/src/lib.rs:129 -> crates/beamc-core/src/encode/mod.rs:147 -> crates/beamc-core/src/encode/mod.rs:163 -> crates/beamc-core/src/encode/x86_64.rs:1579 -> crates/beamc-core/src/encode/x86_64.rs:1097 -> crates/beamc-core/src/encode/x86_64.rs:582"),
    "ENCODE x86_64 AluRI": (None, "crates/beamc-core/src/lib.rs:157 -> crates/beamc-core/src/lib.rs:129 -> crates/beamc-core/src/encode/mod.rs:147 -> crates/beamc-core/src/encode/mod.rs:163 -> crates/beamc-core/src/encode/x86_64.rs:1579 -> crates/beamc-core/src/encode/x86_64.rs:1097 -> crates/beamc-core/src/encode/x86_64.rs:583"),
    "ENCODE x86_64 MulOvf": (None, "crates/beamc-core/src/lib.rs:157 -> crates/beamc-core/src/lib.rs:129 -> crates/beamc-core/src/encode/mod.rs:147 -> crates/beamc-core/src/encode/mod.rs:163 -> crates/beamc-core/src/encode/x86_64.rs:1579 -> crates/beamc-core/src/encode/x86_64.rs:1097 -> crates/beamc-core/src/encode/x86_64.rs:584"),
    "ENCODE x86_64 Shift": (None, "crates/beamc-core/src/lib.rs:157 -> crates/beamc-core/src/lib.rs:129 -> crates/beamc-core/src/encode/mod.rs:147 -> crates/beamc-core/src/encode/mod.rs:163 -> crates/beamc-core/src/encode/x86_64.rs:1579 -> crates/beamc-core/src/encode/x86_64.rs:1097 -> crates/beamc-core/src/encode/x86_64.rs:585"),
    "ENCODE x86_64 Bswap": (None, "crates/beamc-core/src/lib.rs:157 -> crates/beamc-core/src/lib.rs:129 -> crates/beamc-core/src/encode/mod.rs:147 -> crates/beamc-core/src/encode/mod.rs:163 -> crates/beamc-core/src/encode/x86_64.rs:1579 -> crates/beamc-core/src/encode/x86_64.rs:1097 -> crates/beamc-core/src/encode/x86_64.rs:722"),
    "ENCODE x86_64 RorRI": (None, "crates/beamc-core/src/lib.rs:157 -> crates/beamc-core/src/lib.rs:129 -> crates/beamc-core/src/encode/mod.rs:147 -> crates/beamc-core/src/encode/mod.rs:163 -> crates/beamc-core/src/encode/x86_64.rs:1579 -> crates/beamc-core/src/encode/x86_64.rs:1097 -> crates/beamc-core/src/encode/x86_64.rs:723"),
    "ENCODE x86_64 FloatBin": (None, "crates/beamc-core/src/lib.rs:157 -> crates/beamc-core/src/lib.rs:129 -> crates/beamc-core/src/encode/mod.rs:147 -> crates/beamc-core/src/encode/mod.rs:163 -> crates/beamc-core/src/encode/x86_64.rs:1579 -> crates/beamc-core/src/encode/x86_64.rs:1097 -> crates/beamc-core/src/encode/x86_64.rs:724"),
    "ENCODE x86_64 FloatSqrt": (None, "crates/beamc-core/src/lib.rs:157 -> crates/beamc-core/src/lib.rs:129 -> crates/beamc-core/src/encode/mod.rs:147 -> crates/beamc-core/src/encode/mod.rs:163 -> crates/beamc-core/src/encode/x86_64.rs:1579 -> crates/beamc-core/src/encode/x86_64.rs:1097 -> crates/beamc-core/src/encode/x86_64.rs:725"),
    "ENCODE x86_64 IntToFloat": (None, "crates/beamc-core/src/lib.rs:157 -> crates/beamc-core/src/lib.rs:129 -> crates/beamc-core/src/encode/mod.rs:147 -> crates/beamc-core/src/encode/mod.rs:163 -> crates/beamc-core/src/encode/x86_64.rs:1579 -> crates/beamc-core/src/encode/x86_64.rs:1097 -> crates/beamc-core/src/encode/x86_64.rs:740"),
    "ENCODE x86_64 FloatToInt": (None, "crates/beamc-core/src/lib.rs:157 -> crates/beamc-core/src/lib.rs:129 -> crates/beamc-core/src/encode/mod.rs:147 -> crates/beamc-core/src/encode/mod.rs:163 -> crates/beamc-core/src/encode/x86_64.rs:1579 -> crates/beamc-core/src/encode/x86_64.rs:1097 -> crates/beamc-core/src/encode/x86_64.rs:744"),
    "ENCODE x86_64 CmpRR": (None, "crates/beamc-core/src/lib.rs:157 -> crates/beamc-core/src/lib.rs:129 -> crates/beamc-core/src/encode/mod.rs:147 -> crates/beamc-core/src/encode/mod.rs:163 -> crates/beamc-core/src/encode/x86_64.rs:1579 -> crates/beamc-core/src/encode/x86_64.rs:1097 -> crates/beamc-core/src/encode/x86_64.rs:586"),
    "ENCODE x86_64 CmpRI": (None, "crates/beamc-core/src/lib.rs:157 -> crates/beamc-core/src/lib.rs:129 -> crates/beamc-core/src/encode/mod.rs:147 -> crates/beamc-core/src/encode/mod.rs:163 -> crates/beamc-core/src/encode/x86_64.rs:1579 -> crates/beamc-core/src/encode/x86_64.rs:1097 -> crates/beamc-core/src/encode/x86_64.rs:587"),
    "ENCODE x86_64 SetCC": (None, "crates/beamc-core/src/lib.rs:157 -> crates/beamc-core/src/lib.rs:129 -> crates/beamc-core/src/encode/mod.rs:147 -> crates/beamc-core/src/encode/mod.rs:163 -> crates/beamc-core/src/encode/x86_64.rs:1579 -> crates/beamc-core/src/encode/x86_64.rs:1097 -> crates/beamc-core/src/encode/x86_64.rs:588"),
    "ENCODE x86_64 LoadIdx": (None, "crates/beamc-core/src/lib.rs:157 -> crates/beamc-core/src/lib.rs:129 -> crates/beamc-core/src/encode/mod.rs:147 -> crates/beamc-core/src/encode/mod.rs:163 -> crates/beamc-core/src/encode/x86_64.rs:1579 -> crates/beamc-core/src/encode/x86_64.rs:1097 -> crates/beamc-core/src/encode/x86_64.rs:716"),
    "ENCODE x86_64 FloatCmp": (None, "crates/beamc-core/src/lib.rs:157 -> crates/beamc-core/src/lib.rs:129 -> crates/beamc-core/src/encode/mod.rs:147 -> crates/beamc-core/src/encode/mod.rs:163 -> crates/beamc-core/src/encode/x86_64.rs:1579 -> crates/beamc-core/src/encode/x86_64.rs:1097 -> crates/beamc-core/src/encode/x86_64.rs:745"),
    "ENCODE aarch64 MovRR": (None, "crates/beamc-core/src/lib.rs:157 -> crates/beamc-core/src/lib.rs:129 -> crates/beamc-core/src/encode/mod.rs:147 -> crates/beamc-core/src/encode/mod.rs:164 -> crates/beamc-core/src/encode/aarch64.rs:1861 -> crates/beamc-core/src/encode/aarch64.rs:1404 -> crates/beamc-core/src/encode/aarch64.rs:849"),
    "ENCODE aarch64 MovRI": (None, "crates/beamc-core/src/lib.rs:157 -> crates/beamc-core/src/lib.rs:129 -> crates/beamc-core/src/encode/mod.rs:147 -> crates/beamc-core/src/encode/mod.rs:164 -> crates/beamc-core/src/encode/aarch64.rs:1861 -> crates/beamc-core/src/encode/aarch64.rs:1404 -> crates/beamc-core/src/encode/aarch64.rs:867"),
    "ENCODE aarch64 Load": (None, "crates/beamc-core/src/lib.rs:157 -> crates/beamc-core/src/lib.rs:129 -> crates/beamc-core/src/encode/mod.rs:147 -> crates/beamc-core/src/encode/mod.rs:164 -> crates/beamc-core/src/encode/aarch64.rs:1861 -> crates/beamc-core/src/encode/aarch64.rs:1404 -> crates/beamc-core/src/encode/aarch64.rs:868"),
    "ENCODE aarch64 Store": (None, "crates/beamc-core/src/lib.rs:157 -> crates/beamc-core/src/lib.rs:129 -> crates/beamc-core/src/encode/mod.rs:147 -> crates/beamc-core/src/encode/mod.rs:164 -> crates/beamc-core/src/encode/aarch64.rs:1861 -> crates/beamc-core/src/encode/aarch64.rs:1404 -> crates/beamc-core/src/encode/aarch64.rs:869"),
    "ENCODE aarch64 Lea": (None, "crates/beamc-core/src/lib.rs:157 -> crates/beamc-core/src/lib.rs:129 -> crates/beamc-core/src/encode/mod.rs:147 -> crates/beamc-core/src/encode/mod.rs:164 -> crates/beamc-core/src/encode/aarch64.rs:1861 -> crates/beamc-core/src/encode/aarch64.rs:1404 -> crates/beamc-core/src/encode/aarch64.rs:870"),
    "ENCODE aarch64 AluRR": (None, "crates/beamc-core/src/lib.rs:157 -> crates/beamc-core/src/lib.rs:129 -> crates/beamc-core/src/encode/mod.rs:147 -> crates/beamc-core/src/encode/mod.rs:164 -> crates/beamc-core/src/encode/aarch64.rs:1861 -> crates/beamc-core/src/encode/aarch64.rs:1404 -> crates/beamc-core/src/encode/aarch64.rs:871"),
    "ENCODE aarch64 AluRI": (None, "crates/beamc-core/src/lib.rs:157 -> crates/beamc-core/src/lib.rs:129 -> crates/beamc-core/src/encode/mod.rs:147 -> crates/beamc-core/src/encode/mod.rs:164 -> crates/beamc-core/src/encode/aarch64.rs:1861 -> crates/beamc-core/src/encode/aarch64.rs:1404 -> crates/beamc-core/src/encode/aarch64.rs:872"),
    "ENCODE aarch64 MulOvf": (None, "crates/beamc-core/src/lib.rs:157 -> crates/beamc-core/src/lib.rs:129 -> crates/beamc-core/src/encode/mod.rs:147 -> crates/beamc-core/src/encode/mod.rs:164 -> crates/beamc-core/src/encode/aarch64.rs:1861 -> crates/beamc-core/src/encode/aarch64.rs:1404 -> crates/beamc-core/src/encode/aarch64.rs:873"),
    "ENCODE aarch64 Shift": (None, "crates/beamc-core/src/lib.rs:157 -> crates/beamc-core/src/lib.rs:129 -> crates/beamc-core/src/encode/mod.rs:147 -> crates/beamc-core/src/encode/mod.rs:164 -> crates/beamc-core/src/encode/aarch64.rs:1861 -> crates/beamc-core/src/encode/aarch64.rs:1404 -> crates/beamc-core/src/encode/aarch64.rs:879"),
    "ENCODE aarch64 Bswap": (None, "crates/beamc-core/src/lib.rs:157 -> crates/beamc-core/src/lib.rs:129 -> crates/beamc-core/src/encode/mod.rs:147 -> crates/beamc-core/src/encode/mod.rs:164 -> crates/beamc-core/src/encode/aarch64.rs:1861 -> crates/beamc-core/src/encode/aarch64.rs:1404 -> crates/beamc-core/src/encode/aarch64.rs:1043"),
    "ENCODE aarch64 RorRI": (None, "crates/beamc-core/src/lib.rs:157 -> crates/beamc-core/src/lib.rs:129 -> crates/beamc-core/src/encode/mod.rs:147 -> crates/beamc-core/src/encode/mod.rs:164 -> crates/beamc-core/src/encode/aarch64.rs:1861 -> crates/beamc-core/src/encode/aarch64.rs:1404 -> crates/beamc-core/src/encode/aarch64.rs:1044"),
    "ENCODE aarch64 FloatBin": (None, "crates/beamc-core/src/lib.rs:157 -> crates/beamc-core/src/lib.rs:129 -> crates/beamc-core/src/encode/mod.rs:147 -> crates/beamc-core/src/encode/mod.rs:164 -> crates/beamc-core/src/encode/aarch64.rs:1861 -> crates/beamc-core/src/encode/aarch64.rs:1404 -> crates/beamc-core/src/encode/aarch64.rs:1045"),
    "ENCODE aarch64 FloatSqrt": (None, "crates/beamc-core/src/lib.rs:157 -> crates/beamc-core/src/lib.rs:129 -> crates/beamc-core/src/encode/mod.rs:147 -> crates/beamc-core/src/encode/mod.rs:164 -> crates/beamc-core/src/encode/aarch64.rs:1861 -> crates/beamc-core/src/encode/aarch64.rs:1404 -> crates/beamc-core/src/encode/aarch64.rs:1046"),
    "ENCODE aarch64 IntToFloat": (None, "crates/beamc-core/src/lib.rs:157 -> crates/beamc-core/src/lib.rs:129 -> crates/beamc-core/src/encode/mod.rs:147 -> crates/beamc-core/src/encode/mod.rs:164 -> crates/beamc-core/src/encode/aarch64.rs:1861 -> crates/beamc-core/src/encode/aarch64.rs:1404 -> crates/beamc-core/src/encode/aarch64.rs:1048"),
    "ENCODE aarch64 FloatToInt": (None, "crates/beamc-core/src/lib.rs:157 -> crates/beamc-core/src/lib.rs:129 -> crates/beamc-core/src/encode/mod.rs:147 -> crates/beamc-core/src/encode/mod.rs:164 -> crates/beamc-core/src/encode/aarch64.rs:1861 -> crates/beamc-core/src/encode/aarch64.rs:1404 -> crates/beamc-core/src/encode/aarch64.rs:1049"),
    "ENCODE aarch64 CmpRR": (None, "crates/beamc-core/src/lib.rs:157 -> crates/beamc-core/src/lib.rs:129 -> crates/beamc-core/src/encode/mod.rs:147 -> crates/beamc-core/src/encode/mod.rs:164 -> crates/beamc-core/src/encode/aarch64.rs:1861 -> crates/beamc-core/src/encode/aarch64.rs:1404 -> crates/beamc-core/src/encode/aarch64.rs:880"),
    "ENCODE aarch64 CmpRI": (None, "crates/beamc-core/src/lib.rs:157 -> crates/beamc-core/src/lib.rs:129 -> crates/beamc-core/src/encode/mod.rs:147 -> crates/beamc-core/src/encode/mod.rs:164 -> crates/beamc-core/src/encode/aarch64.rs:1861 -> crates/beamc-core/src/encode/aarch64.rs:1404 -> crates/beamc-core/src/encode/aarch64.rs:881"),
    "ENCODE aarch64 SetCC": (None, "crates/beamc-core/src/lib.rs:157 -> crates/beamc-core/src/lib.rs:129 -> crates/beamc-core/src/encode/mod.rs:147 -> crates/beamc-core/src/encode/mod.rs:164 -> crates/beamc-core/src/encode/aarch64.rs:1861 -> crates/beamc-core/src/encode/aarch64.rs:1404 -> crates/beamc-core/src/encode/aarch64.rs:882"),
    "ENCODE aarch64 LoadIdx": (None, "crates/beamc-core/src/lib.rs:157 -> crates/beamc-core/src/lib.rs:129 -> crates/beamc-core/src/encode/mod.rs:147 -> crates/beamc-core/src/encode/mod.rs:164 -> crates/beamc-core/src/encode/aarch64.rs:1861 -> crates/beamc-core/src/encode/aarch64.rs:1404 -> crates/beamc-core/src/encode/aarch64.rs:1037"),
    "ENCODE aarch64 FloatCmp": (None, "crates/beamc-core/src/lib.rs:157 -> crates/beamc-core/src/lib.rs:129 -> crates/beamc-core/src/encode/mod.rs:147 -> crates/beamc-core/src/encode/mod.rs:164 -> crates/beamc-core/src/encode/aarch64.rs:1861 -> crates/beamc-core/src/encode/aarch64.rs:1404 -> crates/beamc-core/src/encode/aarch64.rs:1050"),
    # MachEv byte facts on the direct emit_op branch (Front B's R11 audit, main 4eeec63); stub / site /
    # pair contexts are ENC-STUB-BYTES.
    "MACHEV x86_64 FrameEnter": (None, "crates/beamc-core/src/lib.rs:157 -> crates/beamc-core/src/lib.rs:129 -> crates/beamc-core/src/encode/mod.rs:147 -> crates/beamc-core/src/encode/mod.rs:163 -> crates/beamc-core/src/encode/x86_64.rs:1579 -> crates/beamc-core/src/encode/x86_64.rs:1097 -> crates/beamc-core/src/encode/x86_64.rs:674"),
    "MACHEV x86_64 FrameExit": (None, "crates/beamc-core/src/lib.rs:157 -> crates/beamc-core/src/lib.rs:129 -> crates/beamc-core/src/encode/mod.rs:147 -> crates/beamc-core/src/encode/mod.rs:163 -> crates/beamc-core/src/encode/x86_64.rs:1579 -> crates/beamc-core/src/encode/x86_64.rs:1097 -> crates/beamc-core/src/encode/x86_64.rs:693"),
    "MACHEV x86_64 Ret": (None, "crates/beamc-core/src/lib.rs:157 -> crates/beamc-core/src/lib.rs:129 -> crates/beamc-core/src/encode/mod.rs:147 -> crates/beamc-core/src/encode/mod.rs:163 -> crates/beamc-core/src/encode/x86_64.rs:1579 -> crates/beamc-core/src/encode/x86_64.rs:1097 -> crates/beamc-core/src/encode/x86_64.rs:696"),
    "MACHEV x86_64 Trap": (None, "crates/beamc-core/src/lib.rs:157 -> crates/beamc-core/src/lib.rs:129 -> crates/beamc-core/src/encode/mod.rs:147 -> crates/beamc-core/src/encode/mod.rs:163 -> crates/beamc-core/src/encode/x86_64.rs:1579 -> crates/beamc-core/src/encode/x86_64.rs:1097 -> crates/beamc-core/src/encode/x86_64.rs:697"),
    "MACHEV x86_64 CallFunc": (None, "crates/beamc-core/src/lib.rs:157 -> crates/beamc-core/src/lib.rs:129 -> crates/beamc-core/src/encode/mod.rs:147 -> crates/beamc-core/src/encode/mod.rs:163 -> crates/beamc-core/src/encode/x86_64.rs:1579 -> crates/beamc-core/src/encode/x86_64.rs:1097 -> crates/beamc-core/src/encode/x86_64.rs:609"),
    "MACHEV x86_64 CallInd": (None, "crates/beamc-core/src/lib.rs:157 -> crates/beamc-core/src/lib.rs:129 -> crates/beamc-core/src/encode/mod.rs:147 -> crates/beamc-core/src/encode/mod.rs:163 -> crates/beamc-core/src/encode/x86_64.rs:1579 -> crates/beamc-core/src/encode/x86_64.rs:1097 -> crates/beamc-core/src/encode/x86_64.rs:709"),
    "MACHEV x86_64 TailJmpFunc": (None, "crates/beamc-core/src/lib.rs:157 -> crates/beamc-core/src/lib.rs:129 -> crates/beamc-core/src/encode/mod.rs:147 -> crates/beamc-core/src/encode/mod.rs:163 -> crates/beamc-core/src/encode/x86_64.rs:1579 -> crates/beamc-core/src/encode/x86_64.rs:1097 -> crates/beamc-core/src/encode/x86_64.rs:644"),
    "MACHEV x86_64 TailJmpInd": (None, "crates/beamc-core/src/lib.rs:157 -> crates/beamc-core/src/lib.rs:129 -> crates/beamc-core/src/encode/mod.rs:147 -> crates/beamc-core/src/encode/mod.rs:163 -> crates/beamc-core/src/encode/x86_64.rs:1579 -> crates/beamc-core/src/encode/x86_64.rs:1097 -> crates/beamc-core/src/encode/x86_64.rs:715"),
    "MACHEV x86_64 CallRt": (None, "crates/beamc-core/src/lib.rs:157 -> crates/beamc-core/src/lib.rs:129 -> crates/beamc-core/src/encode/mod.rs:147 -> crates/beamc-core/src/encode/mod.rs:163 -> crates/beamc-core/src/encode/x86_64.rs:1579 -> crates/beamc-core/src/encode/x86_64.rs:1081 -> crates/beamc-core/src/encode/x86_64.rs:1083 -> crates/beamc-core/src/encode/x86_64.rs:609"),
    "MACHEV aarch64 FrameEnter": (None, "crates/beamc-core/src/lib.rs:157 -> crates/beamc-core/src/lib.rs:129 -> crates/beamc-core/src/encode/mod.rs:147 -> crates/beamc-core/src/encode/mod.rs:164 -> crates/beamc-core/src/encode/aarch64.rs:1861 -> crates/beamc-core/src/encode/aarch64.rs:1404 -> crates/beamc-core/src/encode/aarch64.rs:969"),
    "MACHEV aarch64 FrameExit": (None, "crates/beamc-core/src/lib.rs:157 -> crates/beamc-core/src/lib.rs:129 -> crates/beamc-core/src/encode/mod.rs:147 -> crates/beamc-core/src/encode/mod.rs:164 -> crates/beamc-core/src/encode/aarch64.rs:1861 -> crates/beamc-core/src/encode/aarch64.rs:1404 -> crates/beamc-core/src/encode/aarch64.rs:1014"),
    "MACHEV aarch64 Ret": (None, "crates/beamc-core/src/lib.rs:157 -> crates/beamc-core/src/lib.rs:129 -> crates/beamc-core/src/encode/mod.rs:147 -> crates/beamc-core/src/encode/mod.rs:164 -> crates/beamc-core/src/encode/aarch64.rs:1861 -> crates/beamc-core/src/encode/aarch64.rs:1404 -> crates/beamc-core/src/encode/aarch64.rs:1017"),
    "MACHEV aarch64 Trap": (None, "crates/beamc-core/src/lib.rs:157 -> crates/beamc-core/src/lib.rs:129 -> crates/beamc-core/src/encode/mod.rs:147 -> crates/beamc-core/src/encode/mod.rs:164 -> crates/beamc-core/src/encode/aarch64.rs:1861 -> crates/beamc-core/src/encode/aarch64.rs:1404 -> crates/beamc-core/src/encode/aarch64.rs:1018"),
    "MACHEV aarch64 CallFunc": (None, "crates/beamc-core/src/lib.rs:157 -> crates/beamc-core/src/lib.rs:129 -> crates/beamc-core/src/encode/mod.rs:147 -> crates/beamc-core/src/encode/mod.rs:164 -> crates/beamc-core/src/encode/aarch64.rs:1861 -> crates/beamc-core/src/encode/aarch64.rs:1404 -> crates/beamc-core/src/encode/aarch64.rs:903"),
    "MACHEV aarch64 CallInd": (None, "crates/beamc-core/src/lib.rs:157 -> crates/beamc-core/src/lib.rs:129 -> crates/beamc-core/src/encode/mod.rs:147 -> crates/beamc-core/src/encode/mod.rs:164 -> crates/beamc-core/src/encode/aarch64.rs:1861 -> crates/beamc-core/src/encode/aarch64.rs:1404 -> crates/beamc-core/src/encode/aarch64.rs:1030"),
    "MACHEV aarch64 TailJmpFunc": (None, "crates/beamc-core/src/lib.rs:157 -> crates/beamc-core/src/lib.rs:129 -> crates/beamc-core/src/encode/mod.rs:147 -> crates/beamc-core/src/encode/mod.rs:164 -> crates/beamc-core/src/encode/aarch64.rs:1861 -> crates/beamc-core/src/encode/aarch64.rs:1404 -> crates/beamc-core/src/encode/aarch64.rs:939"),
    "MACHEV aarch64 TailJmpInd": (None, "crates/beamc-core/src/lib.rs:157 -> crates/beamc-core/src/lib.rs:129 -> crates/beamc-core/src/encode/mod.rs:147 -> crates/beamc-core/src/encode/mod.rs:164 -> crates/beamc-core/src/encode/aarch64.rs:1861 -> crates/beamc-core/src/encode/aarch64.rs:1404 -> crates/beamc-core/src/encode/aarch64.rs:1036"),
    "MACHEV aarch64 CallRt": (None, "crates/beamc-core/src/lib.rs:157 -> crates/beamc-core/src/lib.rs:129 -> crates/beamc-core/src/encode/mod.rs:147 -> crates/beamc-core/src/encode/mod.rs:164 -> crates/beamc-core/src/encode/aarch64.rs:1861 -> crates/beamc-core/src/encode/aarch64.rs:1397 -> crates/beamc-core/src/encode/aarch64.rs:1399 -> crates/beamc-core/src/encode/aarch64.rs:903"),
    "FIELD orchestration": (None, "crates/beamc-core/src/lib.rs:157"),
}
# Top-level fields proved and deleted (each a former [O] row); evidence keys "FIELD <name>".
# prepareStage (an identity stage) is default-build only: the certified build does not run the optimizer.
PROVED_FIELDS = ["orchestration"]
SPINE_FIELDS = ["simulates", "progress", "liftHop", "lowHop"]
SPINE_LAYERS = ["BACKEND-COMPOSE: premises", "MachEv (G1)"]
# Layers owed only by a build that runs the optimizer (the certified build bypasses it,
# OptimizeStep): counted apart as DEFAULT-BUILD, never in OPEN TOTAL; a pass brought back into
# the certified build moves its rows back.
DEFAULT_BUILD_LAYERS = ["optimizer: input premises", "optimizer: 7 Route B validators",
                        "optimizer: items absorbed", "OPT-EXT:"]
SPINE_CLOSURE = "no dated closing PR for any spine item"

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
    "L-EXT L2 / L3 / L5 on programExt (review of #1073): the discharged stages (LowerRtResumable.erased_stage, inserted_stage, rebuilt_stage; LowerRtLiteralTrace.apply_moves_stage) still assume the old CoreToFullSsa.program of both sides, so on a program with extended rows (every real whole program) they give nothing; restate them on programExt with the ext rows as barriers (C3 barrier / relocation lemmas)",
    "L-LIVE-D1 LiveStepSound beyond the current CoreToFullSsa image (lead ruling 2026-12-10): LiveStep.live_step uses reachable_no_handlers / reachable_no_call_handler (no handler, no caught call, no extended row in the image); when D1 adds extended rows, exception calls and handlers, add the extended-row and handler branches (relation and statement unchanged); .blocked / receive / wait are handled only structurally today (no translated step blocks) and must be covered for real; LiveRoots.reachable_caller_sites / stateRel_of_rootsKept(_term) rely on the same image (instr_not_ext; grow_raise uses NoReferenceHandlers): after D1 Grow must also cover pushes with a callHandler, unwinding to a handler frame, and the extended-row branches",
]
# OPT-IN-LINK (C3, D1): SSA forms the lifter produces that programExt cannot translate yet
# (inputLinks is stated on programExt; D1 a-d, #1007 and #1019 cover the rest). One row per group; the spec owner
# of the matching source-side group is in brackets (SCOPE-FRAGMENT counts the source side apart).
OPT_IN_LINK_OPEN = [
    "IsRecordAccessible (lift.rs:3143): the scope is a load-time literal in the source but a runtime operand in lift (N-A1, RC); the other type tests are in programExt (Prim.typeTest)",
    "GetRecordField / PutRecord incl. anonymous update (lift.rs:3677/3804) [F-B F4]",
    "RecvTimeout (lift.rs:2992) [F-A F6]",
    "NifStart query [M,F,A]: needs a runtime oracle (Front C) (lift.rs:2625); the old marker [] is in programExt (#1007)",
]
# P-LOWSEM-LINK (C3, D1): forms only lower_rt produces.
LOWLINK_OPEN = [
    "FloatArithUnchecked (lower_rt.rs:3309) [spec: Front C]",
    "PutRecord split (lower_rt.rs:2852) [spec: Front C; the opcode itself is the OPT-IN-LINK GetRecordField / PutRecord row]",
]
WEIGHTS = {
    "liftHop": (6, "absorbed: LIFT-AGREE, LIFT-COVER, LIFT-DIVERGE, LIFT-BLOCK, LIFT-REPR, RESUME-SCOPE lift (#925); Front C decomposition pending; L2-L4 cover only the fragment the reference front end decodes today, and an L4b row is added when an F group of SCOPE-FRAGMENT lands; the L1 equivalence project = programExt ∘ lift is the separate field LIFT-PROJECT and not in this weight"),
    "liftProject": (1, "the L1 equivalence programExt = project ∘ LiftSsaExt.program, including the two NifStart branches and the boxed part of boolRep; weight pending Front C's split"),
    "inputLinks": (len(OPT_IN_LINK_OPEN), "C3 D1 inventory: " + "; ".join(OPT_IN_LINK_OPEN)),
    "lowLinks": (len(LOWLINK_OPEN), "C3 D1 inventory: " + "; ".join(LOWLINK_OPEN)),
    "lowHop": (len(LOWHOP_OPEN), "owner decomposition: C2 L1-L6, open: " + "; ".join(LOWHOP_OPEN) + "; absorbed P-LOWSEM, LOW-BLOCK, RESUME-SCOPE lower_rt = 3"),
    "simulates": (9, "owner decomposition: V2 G1 MachEv, G2 FullRepr (P-REPR), L1 37 MachOp symbolic steps (on x86 with the Mach env instantiated as logicFlags = shiftFlags = true, which the peephole CmpRI 0 elimination in mach/peephole.rs relies on: CmpZeroFlags::All / ZeroOnly must match flags := (r, 0) / xflags := zero r; the Mach-to-ISA side is proved for both values), L2 SSA symbolic semantics vs FullSsa.exec* (closes only when it holds for the extracted ssa_sym definitions, or the hand-written SsaSym/Mirror.lean is proved equal to them; theorems about the mirror alone do not lower this weight), L3 representation rewrite rules, L4 R-RT contracts into EventABI, L5 traversal + block-entry contract E(c), in-block loop lexicographic rank, L7 SelectionRootsSound; G1/G2 moved here from the compose premises"),
}
# Items the optimizer stage instances absorbed (#925); replaced by K2 / Route B decomposition.
OPTIMIZER_ABSORBED = [
    "OPT-BLOCK (pass proofs that borrow reference_step_unblocked; need .blocked branches once programExt has receive rows; P2 lists the files)",
    "OPT-EXT-DOMAIN (review of #1073): the stage proofs marked closed (All12 / CR families, ProductionOptStageR.stageResumable) still assume the old CoreToFullSsa.program of both sides, so on a program with extended rows (every real whole program) they give nothing; restate each on programExt (ext rows as barriers, C3 barrier / relocation lemmas; per-pass plan with Front K)",
    # OPT-OUT-LINK (C3, D1): forms only the optimizer produces
    "OPT-OUT-LINK FloatArith(Sqrt) (opt/unbox.rs:300) [spec: Front C]",
    "OPT-OUT-LINK FloatCmp (opt/unbox.rs:121) [spec: Front C]",
    "OPT-OUT-LINK FloatTrunc (opt/unbox.rs:385) [spec: Front C]",
    "OPT-OUT-LINK IntBitOp (opt/spec.rs:620,656; opt/unbox.rs:822,837) [spec: Front C]",
    # RESUME-SCOPE optimizer, split by pass family: proved families whose resumable hop
    # is not handed over yet; the 7 families P2-a/b migrated (identity, GVN, DCE, Fold, Forward,
    # RU, merge) are not listed
    "RESUME-SCOPE TCO (P2)", "RESUME-SCOPE Licm (P2)", "RESUME-SCOPE Peephole (P2)",
    "RESUME-SCOPE Cfg (P2)", "RESUME-SCOPE Sink (P2)", "RESUME-SCOPE UnboxFloats (P2)",
    "RESUME-SCOPE UnboxInts (P2)", "RESUME-SCOPE Bsm (P2)", "RESUME-SCOPE Sroa (P2)",
    "RESUME-SCOPE FullTrace bypass (P2)",
]

LARGE = {
    "lowHop": "C2, sub-tasks LOWHOP_OPEN (L2, L3, L5 discharged on the old CoreToFullSsa.program only; see L-EXT); blocked by D1 (Front C: CoreToFullSsa coverage of MakeCons / Recv* / exc calls / Switch / Raise)",
    "liftHop": "lifter / Front C: a backward ResumableHop from the checked lifter sites (LiftReverse.Coverage) with resumed states related; sub-task count: Front C (pending)",
}
META_REMOVABLE = [
    ("META-EXTRACT-ORCH", "listModules (Top/Pipeline.lean) is SliceModules (crates/beamc-core/src/lib.rs): compile_program reads its raw modules by index from a slice of slices, which Aeneas cannot translate; the rest of compile_program is the extracted compile_program_with (orch slice, ORCH proved: Top.Orch.compileProgram_spec). The glue across slices is trusted here too: each --opaque stage call of the orch slice is resolved by Rust path to that stage slice's translation (BeamcCore/Orch/FunsExternal.lean, hand-written: the same function, with the Beam and Lift slices' CompileError converted field by field), and every type the orch slice translates again is dropped in favour of its canonical translation only after scripts/project-slice.py checked that the two shapes are equal. The native production driver does not call compile_program: it decodes in beamc-driver/src/lib.rs (compile_beams_deferred) -> module_reflection::decode_with_func_masks -> decode_with_reflection(.., ModuleReflection::from_module), and the unextracted from_module wrapper calls the same take_reflection_chunks then the read-only from_parts; that connection is part of this row (and of META-DRIVER). The Wasm path (beamc-wasm tables::ModuleReflection::from_module, also through take_reflection_chunks) is outside the top theorems"),
    ("META-EXTRACT-ENCODE", "Production.ends is ProductionEnds: finish is encode_program followed by module_reflection::attach (read as an Image), extra_external is reflected_fun_ids_for_low, record is ModuleReflection::from_parts; Production.ends0 is ProductionEnds with an empty reflection list, as compile_program and compile_program_certified start"),
    ("META-IMAGE", "an Image is a CompiledProgram as loaded: text with relocations applied, tables by address"),
]
# ASSUMED-DRIVER: assertions about driver code that is not extracted. Each has a
# constructive argument and tests but no Lean proof; it is neither an open formal obligation nor
# permanently trusted. Every entry says what would have to be extracted to prove it. Moving an
# item here from OPEN TOTAL is not proof progress: reports give all three numbers.
ASSUMED_DRIVER = [
    ("META-DRIVER", "Production.driver is the composition beamc-driver performs: read and decode the modules itself (decode_with_func_masks, reflection through ModuleReflection::from_module), the parallel pipeline (pipeline.rs: lift, V3 optimizer with its cache, lower_rt, selection, encode with the backend cache, object repacking; with --verify-encoded or --certified, encode::verify::objtab::verify_object_tables (extracted) checks the serialized object's stack-map and line tables, found by symbol, against the validated ones, but with a program descriptor the runtime reaches them through ProgramDesc.stackmap_table / pcln_table, relocated pointers (beamrt program.rs read_native_code), so that the runtime reads the checked bytes closes only with the relocation check of V1.7d-b), write the object, invoke the linker; it does not call beamc_core::compile_program",
     "extract beamc-driver's build path (main.rs / build.rs) up to the linker invocation"),
    ("META-DRIVER-ORDER", "Production.canonicalOrder is beamc-driver's canonical_module_order / CanonicalInputs::new (#916): after decoding, the input modules sorted by name, on_load modules keeping their input order; the top theorems speak about the source program of that order",
     "move canonical_module_order into beamc-core (extracted, P3 with ORCH) and prove it is that permutation"),
]
# Explicit binders of the top theorems (read from Top.lean): every one must be classified here.
# "premise" rows are what a user of the theorem must guarantee separately; they are counted in
# PREMISES so that rewriting an [O] field as a premise never makes a number disappear.
THEOREM_BINDERS = {
    "model": ("parameter", "the native runtime model (TCB: META-LOAD, META-RT, TCB-ORACLE)"),
    "prod": ("parameter", "the production functions (META / ASSUMED-DRIVER rows)"),
    "ran": ("hypothesis", "the driver produced obj: what the theorem is about"),
    "obligations": ("open", "EndToEndObligations: OPEN TOTAL"),
    "coherent": ("premise", "NativeModel.Coherent: the model's message / call events agree with the runtime oracle (guaranteed by the trusted model)"),
    "linked": ("premise", "LinkAgrees: model.link is the compiler's atom table (guaranteed by the loader / runtime model)"),
    "booting": ("premise", "NativeModel.BootsAtExports at the ISA's pc: the model's boot is an ExportBoot (Top/Boot.lean): processes start only at the image's export entries with the pc there, and every entry can be started; what stays trusted is ExportBoot.entered (META-LOAD)"),
    "fragment": ("premise", "InFragmentAll: every decoded module lies in the modelled fragment (Top/Fragment.lean; what remains to widen it is the SCOPE-FRAGMENT layer)"),
    "interned": ("premise", "NativeModel.InternedAtomsAgree: beamrt interns the caller-sensitive atoms erlang / load_nif after the loader's table: at their index in model.link.names when the program has them, past the table otherwise (META-RT class: guaranteed by the runtime loader, not proved)"),
}
# Hypotheses inside the conclusion (read from Top.lean): "domain" rows only range the statement
# over its subject; "premise" rows are guaranteed outside the proof and counted in PREMISES.
CONCLUSION_ANTECEDENTS = {
    "model.boot": ("domain", "every process the loader starts"),
    "call.args.length": ("domain", "every argument list the runtime accepts (at most CTX_X_MAX_ARGS)"),
    "obj.entries": ("domain", "every exported entry of the image (each one can be booted; that the table is complete is BOOT-ENTRY)"),
    "SourceBoot": ("domain", "every source entry of that process"),
    "SafeFrom": ("premise", "the source has defined behavior from the entry across every block and wake-up (guaranteed by the user: the BEAM program)"),
}
CONCLUSION_PREMISES = [(k, v[1]) for k, v in CONCLUSION_ANTECEDENTS.items() if v[0] == "premise"]
# R10 for the premises: a Lean witness on a real compiled object (theorem name), or a registration
# "not instantiated: <why>". Every premise must have an entry; a witness must be a theorem in proofs/.
PREMISE_EVIDENCE = {
    "coherent": (None, "not instantiated: needs a NativeModel built from the runtime oracle (V2 / RC)"),
    "linked": (None, "not instantiated: needs the atom table of a real compiled object against a loader model (C3 / RC)"),
    "booting": (None, "not instantiated: needs an ExportBoot for the target's register representation FullRepr (V2)"),
    "interned": ("BeamcProofs.Top.RuntimeLinkedWitness.echo_agrees", "the runtime ids of erlang / load_nif (25 / 33) on the echo fixture's real lifted atom table; no_load_nif_agrees for the table without load_nif (#1086); the runtime side (beamrt registers the program's atoms first) is RC's test, row 24'' of F0.md"),
    "fragment": (None, "not instantiated: E1 adds an InFragment witness on the decoded f0.beam outside the Top closure"),
    "SafeFrom": ("BeamcProofs.Top.F0Safe.f0Module_safeFrom", "on the reference projection of f0.beam (#1121): no run from an export gets stuck under every runtime; the module is hand-transcribed, pending its identification with RunTrace's st.beam (F0.md rows 0 / 4, P4); the general part f0_safeFrom holds for every source with F0Shape"),
}
TCB = [
    ("TCB-LINK", "the system linker and the runtime loader place the object as Image describes (relocations applied, tables by address)"),
    ("META-LOAD", "ExportBoot.entered is the state of the compiled code's entry after beamrt's spawn trampoline (start_compiled, make_process, copy_args, the boxed entry of spawn_compiled) for at most CTX_X_MAX_ARGS arguments, and every beamrt start at an exported function goes through it; a spawn whose argument copy collects and leaves a pending exit never reaches the entry (the process exits before running); that boot has the ExportBoot shape at the ISA's pc is the premise booting, that the export table is complete is BOOT-ENTRY; closure starts are the open item BOOT-CLOSURE"),
    ("TCB-ORACLE", "single-process semantics: message arrival, send, spawn, links / monitors, registered names and ETS exist only in World and the oracles runtime.invokeBif / send / wait, which are faithful to beamrt (that the native wait agrees with runtime.wait is not trusted: it is the open row RT-RECVWAIT). The other agreements of the ABI with the oracle (send, recv, apply / fun calls) are the explicit premise NativeModel.Coherent, not part of the TCB"),
    ("META-RT", "NativeModel.abi / .runtime are faithful to beamrt: R-GC-1, R-GC-CSR, V2's R-RT-*; abi marks exactly the runtime's exits, returns and runtime-call sites (bifAt / gcAt / otherEvent only where beamrt really calls the runtime), so no event edge hides a stuck ISA state from BackendSim.progress (since Front B V1.2 the x86 CF is an Option Bool and reading it undefined, after idiv, is stuck: that this stuck state counts relies on this clause); abi.failStopAt marks exactly the states at which beamrt ends the instance and nothing else: the FatalBlock exits (fatal::out_of_memory: native _exit(75), Wasm FatalBlock kind 1, from the allocator, heap-block, stack-slab, mailbox-node, GC-space and NIF-binary failures; fatal::collection_short and the explicit runtime aborts: native abort(), Wasm kind 2) and the runtime panics on every target (a panic hook ends the instance before any unwinding: native abort(), Wasm FatalBlock kind 2, #1025; the linked runtime archive is panic = abort on every target, #1035); the list is the runtime line's audit of the fail-stop exits at the #972 merge. A fail-stop can cut a runtime primitive in the middle: the trace keeps the events emitted before it, and effects of that primitive outside the instance (data a host port already accepted, a prim_file offset already advanced, a message already queued to one of several receivers) are not events and are not covered; the atoms beamrt interns for native-record errors are Runtime.badfieldAtom / novalueAtom (F-B F4); R-GROW is also stated at the ISA level as X86GrowThunk / A64GrowThunk (Sim/MachToIsa/X86GrowSite.lean, A64GrowMachEv.lean; Front B V1.6b), from which RowSat (.grow) is proved: not instantiated (beamrt's naked_asm thunk, asm_ctx.rs:3721-3790, is outside the extracted code), consistency witnesses x86GrowThunk_consistent / a64GrowThunk_consistent; beamrt collects only when the active frame is at a lower_rt safepoint instruction (GcPoint, lower_rt.instr_is_safepoint_w): inside a runtime call, at a heap check (beamrt_gc_alloc, crates/beamrt/src/exports.rs:823-850), while suspended in a receive (gc::collect_at_suspend, crates/beamrt/src/gc.rs:1398, 1468-1472); a plain reduction yield does not collect and counts as a GC point conservatively"),
    ("TCB-ISA", "the Lean ISA models (Spec x86 / AArch64 step relations, decoders) are faithful to the hardware for the instructions beamc emits; V1.4 adds one AArch64 rule, ExecA64.pair (STP/LDP, Arm ARM C6.2; writeback only with an SP base, LDP rt1 = rt2 and STNP/LDNP excluded), covered by the DiffFuzz executable step (execA64Step sound and complete); V1.5 adds ExecA64.blr (BLR, Arm ARM C6.2) and ExecX86.callReg (CALL r/m64 register form, Intel SDM vol. 2A), both covered by the DiffFuzz executable steps; F0 (ENC-STUB-BYTES) adds ExecX86.testRR (TEST r/m64, r64 register form, opcode 0x85, Intel SDM vol. 2B; flags as AND, operands unchanged), covered by a new execX86Step arm (execX86Step_sound and _complete, now 50/50 ExecX86 rules) and fuzzed against hardware in tools/diff-fuzz/diff_isa.py's cmp/setCC category; SP alignment checks (AArch64 SP-based accesses with a misaligned SP fault on hardware) are not modelled"),
    ("TCB-REFSEM", "the reference semantics (FullBeam / LiftGuard.sourceStep, FullPrim, Runtime) is faithful to OTP 29.1.2: the north star the conclusion is stated against; the evidence is SpecFuzz's Prim.eval-level differential and the module-level differential (tools/diff-fuzz/diff_beam.py over the top-level theorem's source pipeline: v0 on main, v1 with OTP answering BIFs in #1119); known disagreements are the SPEC-OTP rows. With #1118 the spec agrees with OTP on the 1080 v0 programs, given BIF answers from the runner's evalBif and a test linkage (Linkage.builtin is not the runtime's registry there)"),
    ("TCB-AENEAS", "Charon / Aeneas extraction: the extracted Lean functions (BeamcCore/*) behave as the Rust functions of beamc-core they are extracted from"),
    ("TCB-LEAN", "the Lean 4 kernel (4.36) and the three standard axioms propext, Classical.choice, Quot.sound"),
    ("TCB-RT-INFLATE", "beamrt's zlib decoding (zlib_rs 0.6.9, Cargo.lock) of the object's compressed tables: soundness relies on it decoding by RFC 1950/1951 (for any input, a successful decode equals the RFC decoding with the Adler-32 checked; a failure makes loading fail), since a decoder that returned other rows would make beamrt use tables other than the validated ones. At compile time, verify_object_tables decodes every block with the extracted core decoder (encode::verify::inflate) and checks it yields the validated bytes, so the compiler's writer and compressor are not trusted. Runtime code, not extracted, of the same kind as META-RT. Sites: crates/beamrt/src/lazy_blocks.rs:12 (inflate_zlib: compact stack-map chunks, reflection blocks), crates/beamrt/src/pcln.rs:118 (packed line-table blocks). Using the core decoder at run time measured +33% OTP start-up (#1071, bit-serial) and 3.5-5.2x per block table-driven: parked"),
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


def fragment_fields(root):
    src = open(root + "/BeamcProofs/Top/Fragment.lean").read()
    body = re.search(r"^structure InFragment .*?where\n(.*?)\n(?:end|\S)", src, re.S | re.M)
    if not body:
        fail("structure InFragment not found in Top/Fragment.lean")
    fields = re.findall(r"^  (\w+) :", body.group(1), re.M)
    missing = sorted(set(fields) - set(SCOPE_FRAGMENT_OWNERS))
    stale = sorted(set(SCOPE_FRAGMENT_OWNERS) - set(fields))
    if missing or stale:
        fail("SCOPE_FRAGMENT_OWNERS out of sync with InFragment: missing %s, stale %s" % (missing, stale))
    return fields


def theorem_binders(root):
    src = open(root + "/BeamcProofs/Top.lean").read()
    names = set()
    seen_antecedents = set()
    for thm in ("compile_program_sound_x86_64", "compile_program_sound_aarch64"):
        m = re.search(r"^theorem %s (.*?):=" % thm, src, re.S | re.M)
        if not m:
            fail("%s not found in Top.lean" % thm)
        for group in re.findall(r"\(([\w ]+?) :", m.group(1)):
            names |= set(group.split())
        # every hypothesis inside the conclusion (a line ending in an implication) is classified
        for line in m.group(1).splitlines():
            if line.rstrip().endswith("→"):
                text = line.strip().lstrip("(")
                if text.startswith("∀"):  # `∀ call process native, model.boot … →`
                    text = text.split(",", 1)[1].strip()
                head = text.split()[0]
                if head not in CONCLUSION_ANTECEDENTS:
                    fail("unclassified hypothesis in the conclusion of %s: %s" % (thm, line.strip()))
                seen_antecedents.add(head)
    stale = sorted(set(CONCLUSION_ANTECEDENTS) - seen_antecedents)
    if stale:
        fail("CONCLUSION_ANTECEDENTS lists hypotheses the theorems no longer have: %s" % ", ".join(stale))
    unknown = sorted(names - set(THEOREM_BINDERS))
    if unknown:
        fail("unclassified binders of the top theorems: %s (add them to THEOREM_BINDERS)" % ", ".join(unknown))
    return sorted(names)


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
            ("x86_64", "/BeamcProofs/Sim/MachToIsa/X86Frame.lean", "EncodedEvX86"),
            ("aarch64", "/BeamcProofs/Sim/MachToIsa/A64Grow.lean", "EncodedEvA64")]:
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


def spec_malformed(root):
    import glob
    paths = sorted(glob.glob(root + "/BeamcProofs/" + SPEC_MALFORMED_DIR + "/*.lean"))
    if not paths:
        fail("no Lean files under BeamcProofs/" + SPEC_MALFORMED_DIR)
    out = []
    for path in paths:
        n = open(path).read().count(".malformed")
        if n:
            out.append((path.rsplit("/BeamcProofs/", 1)[1], n))
    return out


def known_classes(root):
    import glob
    path = root + "/" + KNOWN_TSV
    if not os.path.exists(path):
        fail("cannot read " + path)
    counts = {}
    for f in [path] + sorted(p for p in glob.glob(os.path.join(os.path.dirname(path), "known*.tsv")) if p != path):
        label = "" if f == path else os.path.basename(f) + ": "
        for line in open(f).read().splitlines():
            if not line.strip() or line.startswith("#"):
                continue
            cols = line.split("\t")
            # Module-level lists (id, OTP, Lean, beamc, label): a row where Lean agrees with
            # OTP is a beamc-only discrepancy, counted by runtime_classes (RT-OTP).
            if f != path and len(cols) == 5 and cols[1] == cols[2]:
                continue
            if f != path and len(cols) != 5:
                fail("%s: a module-level list row has 5 tab-separated columns (id, OTP, Lean, beamc, label): %r"
                     % (f, line[:80]))
            if f == path and len(cols) != 6:
                fail("%s: expected 6 tab-separated columns: %r" % (KNOWN_TSV, line[:80]))
            if len(cols) < 2 or not cols[-1].strip():
                fail("%s: the last column must name the discrepancy class: %r" % (f, line[:80]))
            key = label + cols[-1]
            counts[key] = counts.get(key, 0) + 1
    if not counts:
        fail("%s has no case: SPEC-OTP would read as closed" % KNOWN_TSV)
    landed = {key.split(": ", 1)[-1] for key in counts}
    for cls, _ in SPEC_OTP_PENDING:
        if cls in landed:
            fail("SPEC_OTP_PENDING class %r is now in a known*.tsv: drop the hand row" % cls)
    return sorted(counts.items(), key=lambda kv: -kv[1])


def runtime_classes(root):
    """RT-OTP: rows of the module-level known*.tsv lists (id, OTP, Lean, beamc, label) where
    Lean agrees with OTP and beamc does not: the compiled program or the runtime is wrong, so
    for these programs an obligation of the top theorem is false or META-RT does not hold."""
    import glob
    path = root + "/" + KNOWN_TSV
    counts = {}
    for f in sorted(p for p in glob.glob(os.path.join(os.path.dirname(path), "known*.tsv")) if p != path):
        for line in open(f).read().splitlines():
            if not line.strip() or line.startswith("#"):
                continue
            cols = line.split("\t")
            if len(cols) == 5 and cols[1] == cols[2]:
                if cols[3] == cols[1]:
                    fail("%s: beamc, Lean and OTP agree, which is no discrepancy: %r" % (f, line[:80]))
                key = os.path.basename(f) + ": " + cols[-1]
                counts[key] = counts.get(key, 0) + 1
    return sorted(counts.items(), key=lambda kv: -kv[1])


def evidence_check(root):
    import glob
    repo = root.rsplit("/", 1)[0]
    theorems = set()
    for path in glob.glob(root + "/BeamcProofs/**/*.lean", recursive=True):
        theorems.update(re.findall(r"^(?:private |protected )?theorem ([\w.'?!]+)", open(path).read(), re.M))
    bad = []
    rows = list(EVIDENCE.items()) + [("PREMISE " + k, (w, None)) for k, (w, _) in PREMISE_EVIDENCE.items()]
    for key, (wit, path) in rows:
        if wit is not None and wit.split(".")[-1] not in {t.split(".")[-1] for t in theorems}:
            bad.append("%s: witness %s is not a theorem in proofs/" % (key, wit))
        if path is not None:
            for hop in path.split("->"):
                m = re.match(r"\s*([\w./-]+):(\d+)\s*$", hop)
                if m is None:
                    bad.append("%s: on-path hop %r is not path:line" % (key, hop))
                    continue
                f = repo + "/" + m.group(1)
                if not os.path.exists(f) or int(m.group(2)) > len(open(f).read().splitlines()):
                    bad.append("%s: on-path hop %s does not exist" % (key, hop.strip()))
    if bad:
        fail("EVIDENCE: " + "; ".join(bad))


def main(obligations_file):
    obligations_file = os.path.abspath(obligations_file)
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
    fragment = fragment_fields(root)
    env_ops = effect_ops(root, "EnvEffectOp")
    parts = [set(effect), set(env_ops), set(MACH_CONTROL), set(MACH_EVENT_OPS), set(MACH_DATA_NO_EFFECT)]
    if sum(len(x) for x in parts) != len(ctors) or set().union(*parts) != set(ctors):
        fail("MachOp split (EffectOp / EnvEffectOp / control / MachEv / no effOp meaning) is not a partition of %s"
             % " ".join(ctors))
    opaque_rules = encode_opaque_rules(root)
    malformed = spec_malformed(root)
    known = known_classes(root)
    runtime_known = runtime_classes(root)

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
        ("optimizer: items absorbed by the stage instances (OPT-BLOCK, OPT-OUT-LINK x4, RESUME-SCOPE by family x10)",
         len(OPTIMIZER_ABSORBED), "non-mechanical"),
        ("OPT-EXT: optimizer pass theorems restricted to reference programs", len(OPT_EXT_ITEMS),
         "non-mechanical, rows with file:line"),
        (LIFT_BRIDGE.split(":")[0] + ": caughtCall encoding bridge (next to liftHop)", 1, "non-mechanical"),
        (LIFT_COVER_NEW.split(":")[0] + ": lift sites for newly modelled source instructions (next to liftHop)", 1, "non-mechanical"),
        (LIFT_L4B.split(" (")[0] + ": lift refines the landed F groups (split from liftHop L4)", 1, "non-mechanical"),
        ("DRIVER", len(DRIVER_ITEMS), "non-mechanical"),
        ("SCOPE-VERIFY: validators the conclusion relies on that are off by default", len(SCOPE_VERIFY), "non-mechanical"),
        ("SCOPE-FRAGMENT: InFragment fields (reference semantics fragment)", len(fragment), "mechanical (fields of Top/Fragment.lean)"),
        ("SPEC-MISMATCH: Lean semantics disagrees with production", len(SPEC_MISMATCH), "non-mechanical"),
        ("FAILSTOP: fail-stop model gaps", len(FAILSTOP_GAPS), "non-mechanical"),
        ("SPEC-OTP: known spec / OTP disagreement classes (SpecFuzz known*.tsv, %d cases)" % sum(n for _, n in known),
         len(known) + len(SPEC_OTP_PENDING),
         "mechanical (classes of known*.tsv) + %d pending (by hand)" % len(SPEC_OTP_PENDING)),
        ("RT-OTP: beamc disagrees with both the spec and OTP (runtime / compiler bug; owner RC, #1001) "
         "(module-level known*.tsv rows with Lean = OTP, %d cases)" % sum(n for _, n in runtime_known),
         len(runtime_known), "mechanical (classes of the Lean = OTP != beamc rows of known*.tsv)"),
        ("SPEC-UNMODELED: spec gaps that make a step stuck, not yet split into undefined / unmodeled (%d textual .malformed occurrences)"
         % sum(n for _, n in malformed), 1, "mechanical count, one row"),
        ("IMAGE-DATA: compiler data sections outside Image", 1, "non-mechanical"),
        ("RT-RECVWAIT: native wait agrees with runtime.wait (moved out of TCB-ORACLE)", 1, "non-mechanical"),
        ("BOOT-CLOSURE: processes started with a closure value (spawn/1, spawn/3 with a fun)", 1,
         "non-mechanical"),
        ("META removable by extraction", len(META_REMOVABLE), "non-mechanical"),
        ("encode opaque rules: verify_encoded checks by calling production code (owner B2; closes"
         " when the rule becomes a checker-owned sequence or an extraction; consumed by V1.9)",
         len(opaque_rules), "mechanical (OPAQUE_RULES in scripts/check-verify-extractable.sh)"),
    ]
    for x in DEFAULT_BUILD_LAYERS:
        if len([1 for label, _, _ in layers if label.startswith(x)]) != 1:
            fail("DEFAULT_BUILD_LAYERS entry %r does not match exactly one layer" % x)
    default_layers = [l for l in layers if any(l[0].startswith(x) for x in DEFAULT_BUILD_LAYERS)]
    layers = [l for l in layers if l not in default_layers]
    total = sum(n for _, n, _ in layers)
    default_total = sum(n for _, n, _ in default_layers)
    fields_total = len(plain) + len(deliver)
    print("\n== Open items, layered (scoreboard) ==")
    print("OPEN TOTAL (weighted, authoritative; certified build): %d   FIELDS (Lean fields and rows,"
          " mechanical; without the optimizer input premise rows): %d" % (total, fields_total))
    print("DEFAULT-BUILD (owed only by a build that runs the optimizer; outside the certified build by"
          " SCOPE-PROOFMODE, a scope choice, not progress): %d   (optimizer input premise rows: %d)"
          % (default_total, len(premises)))
    print("OPEN TOTAL + DEFAULT-BUILD (comparable with the totals before the split): %d"
          % (total + default_total))
    binders = theorem_binders(root)
    premises_list = [b for b in binders if THEOREM_BINDERS[b][0] == "premise"]
    print("ASSUMED-DRIVER (driver assertions argued and tested, not proved in Lean): %d   TCB (trusted, permanent): %d"
          % (len(ASSUMED_DRIVER), len(TCB)))
    print("PREMISES (explicit premises of the top theorems, guaranteed outside the proof): %d"
          % (len(premises_list) + len(CONCLUSION_PREMISES)))
    evidence_check(root)
    premise_names = premises_list + [k for k, _ in CONCLUSION_PREMISES]
    if sorted(PREMISE_EVIDENCE) != sorted(premise_names):
        fail("PREMISE_EVIDENCE must name exactly the premises: %s" % ", ".join(premise_names))
    print("PREMISES witnessed on a real object (R10): %d / %d" % (
        sum(PREMISE_EVIDENCE[k][0] is not None for k in premise_names), len(premise_names)))
    proved = (["ENCODE %s %s" % (isa, o) for isa, c in covered.items() for o in effect if o in c]
              + ["ENCODE-ENV %s %s" % (isa, o) for isa in covered for o in env_ops if o in PATCHED.get(isa, [])]
              + ["MACHEV %s %s" % (isa, o) for isa in covered for o in EV_COVERED.get(isa, [])]
              + ["FIELD %s" % f for f in PROVED_FIELDS])
    stale_ev = sorted(k for k in EVIDENCE if not k.startswith("SPINE ") and k not in proved)
    if stale_ev:
        fail("EVIDENCE names rows that are not proved rows: %s" % ", ".join(stale_ev))
    ev = lambda k: EVIDENCE.get(k, (None, None))
    full = [k for k in proved if ev(k)[0] is not None and ev(k)[1] is not None]
    print("PROVED ROWS witnessed and on-path (R10 / R11): %d / %d   (witnessed %d, on-path %d)"
          % (len(full), len(proved), sum(ev(k)[0] is not None for k in proved), sum(ev(k)[1] is not None for k in proved)))
    print("(sub-goals, not counted: %d)" % len(sub))
    for label, n, kind in layers:
        print("  %3d  %-70s [%s]" % (n, label, kind))
    print("  DEFAULT-BUILD layers (not in OPEN TOTAL):")
    for label, n, kind in default_layers:
        print("  %3d  %-70s [%s]" % (n, label, kind))
    field_names = {f[1] for f in plain + deliver}
    missing = [x for x in SPINE_FIELDS if x not in field_names]
    if missing:
        fail("SPINE_FIELDS names fields that are not counted: %s" % ", ".join(missing))
    spine_fields = sum(weight(f[1]) for f in plain + deliver if f[1] in SPINE_FIELDS)
    spine_layers = 0
    for x in SPINE_LAYERS:
        hits = [n for label, n, _ in layers if x in label]
        if len(hits) != 1:
            fail("SPINE_LAYERS entry %r matches %d layers, not exactly one" % (x, len(hits)))
        spine_layers += hits[0]
    spine = spine_fields + spine_layers
    print("\n  SPINE %d / LEAF %d  (spine: %s, %s; %s)" % (
        spine, total - spine, ", ".join(SPINE_FIELDS), ", ".join(SPINE_LAYERS), SPINE_CLOSURE))
    print("\n  top-level [O] fields:")
    for f in plain + deliver:
        big = LARGE.get(f[1])
        w, why = WEIGHTS.get(f[1], (1, ""))
        print("    %-18s %-24s weight %d%s%s" % (f[1], f[3], w, (" (" + why + ")") if why else "",
                                                ("  LARGE: " + big) if big else ""))
    print("  evidence (witnessed / on-path; 'no' = not shown):")
    for k in [("SPINE %s" % f) for f in SPINE_FIELDS] + proved:
        w, p_ = ev(k)
        print("    %-34s witnessed: %-40s on-path: %s" % (k, w or "no", p_ or "no"))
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
        print("    row %-3s %-70s %s  [owner: %s]" % (row, name, subject, INPUT_OWNERS.get(row, "K2")))
    print("  optimizer items:")
    for p in OPTIMIZER_ITEMS:
        print("    " + p)
    print("  OPT-EXT rows:")
    for name, kind, where in OPT_EXT_ITEMS:
        print("    %-46s [%s] %s" % (name, kind, where))
    print("  " + LIFT_BRIDGE)
    print("  " + LIFT_COVER_NEW)
    print("  " + LIFT_L4B)
    print("  DRIVER items:")
    for p in DRIVER_ITEMS:
        print("    " + p)
    print("  SCOPE-FRAGMENT rows (InFragment fields):")
    for f in fragment:
        print("    %-16s %s" % (f, SCOPE_FRAGMENT_OWNERS[f]))
    print("  SCOPE-VERIFY items:")
    for p in SCOPE_VERIFY:
        print("    " + p)
    print("  SPEC-MISMATCH items:")
    for p in SPEC_MISMATCH:
        print("    " + p)
    print("  FAILSTOP items:")
    for p in FAILSTOP_GAPS:
        print("    " + p)
    print("  SPEC-OTP classes (owner F-B; a class closes when known.tsv has no case of it):")
    for cls, n in known:
        print("    %4d  %s" % (n, cls))
    for _, p in SPEC_OTP_PENDING:
        print("     pending  " + p)
    print("  RT-OTP classes (owner RC, #1001; a class closes when no known*.tsv row of it is left):")
    for cls, n in runtime_known:
        print("    %4d  %s" % (n, cls))
    print("  SPEC-UNMODELED (textual .malformed occurrences per file, not producing sites; see SPEC_MALFORMED_DIR):")
    for rel, n in malformed:
        print("    %4d  %s" % (n, rel))
    print("  " + IMAGE_DATA)
    print("  " + RT_RECVWAIT)
    print("  encode opaque rules (verify_encoded):")
    for rid, what, funs, items in opaque_rules:
        print("    %-18s %s: %s  [%s]" % (rid, what, funs, items))
    print("  META removable:")
    for i, d in META_REMOVABLE:
        print("    %-20s %s" % (i, d))
    print("\n== ASSUMED-DRIVER (driver code not extracted; argued and tested, not proved; not counted) ==")
    for i, d, need in ASSUMED_DRIVER:
        print("  %-20s %s\n  %-20s to prove: %s" % (i, d, "", need))
    print("\n== PREMISES of compile_program_sound_x86_64 / _aarch64 (explicit, guaranteed outside the proof) ==")
    for n, d in [(b, THEOREM_BINDERS[b][1]) for b in premises_list] + CONCLUSION_PREMISES:
        w, why = PREMISE_EVIDENCE[n]
        print("  %-20s %s\n  %-20s R10: %s" % (n, d, "", ("witness " + w) if w else why))
    print("\n== TCB (trusted, permanent, not counted) ==")
    for i, d in TCB:
        print("  %-20s %s" % (i, d))

    print("\nreference only: OptimizerStaticRoute.refines (proved) is the default optimizer chain; its"
          " premises are false whenever one of eight passes changes reachable code.")


if __name__ == "__main__":
    main(sys.argv[1])
