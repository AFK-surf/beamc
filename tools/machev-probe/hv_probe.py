#!/usr/bin/env python3
"""hv_probe: the trusted assertions a real run of hello88 could falsify, listed mechanically, each with
the probe that decides it on hello88 or none (lead 12-15: hello-vacuous counts every trusted clause
no probe decides, fail closed).

usage: tools/machev-probe/hv_probe.py [--tsv out.tsv] [--check]
  (run from anywhere; reads the tree the script sits in)

Sources, read from the Lean / scoreboard text (nothing here is typed in by hand except the verdicts):
  LoadsImage.<field>       the fields of `NativeModel.LoadsImage` (Top/General.lean): the runtime /
                           loader conventions of the headline, one per field;
  RowSem.<ctor>.<i>        the top-level conjuncts of each `RowSem.holds` branch (Sim/MachEv.lean),
                           an `if` split into its `then` conjuncts and its `else`;
  RowSat.<i>               the top-level conjuncts of `RowSat` (Sim/MachEv.lean), the `∃ w₁,` body's
                           conjuncts numbered on, `row.collects`'s `if` split as RowSem's;
  TCB.<id>                 the rows of proofs/scoreboard/TCB.jsonl (trusted rows).
Each assertion gets a verdict from VERDICTS below, keyed by its id AND the first words of its text,
so an assertion whose text changes, or a new one, has no verdict until someone gives it one:
  probe:<clauses>          a probe decides all of it (each part, were it wrong on what the run reaches, would
                           turn a check red; one read in part is untested, its note says what is read) on a real run: clauses of
                           check.py's GATED or names of CHECKS below, result in the row's note;
  hv:<HELLO_VACUOUS id>    decided false on hello88 (a HELLO_VACUOUS.jsonl row);
  untested:<TCB_UNTESTED id>  no probe decides it on hello88; a TCB_UNTESTED row registers it (so
                           hello-vacuous already counts it, fail closed);
  untested                 no probe decides it and no row registers it: hello-vacuous should count it
                           but does not yet (listed under "unregistered");
  see:<assertion ids>      (`RowSat`, `RowSem`: all of them) nothing of its own to decide: the assertion is
                           made of others listed here (its
                           note names a probe of what is left); not counted as probed;
  model                    a statement about the model alone (the machine state's own bookkeeping,
                           with no beamrt counterpart a run could falsify), or a branch a Lean proof
                           shows a certified image never takes (the note names the proof): a run of
                           hello88 cannot reach it, so it cannot falsify it.
Output: one line per assertion (id, verdict, source file:line, text), then the counts and the
unregistered list. --check exits 1 when an assertion has no verdict (new, or its text changed) or
a verdict cites an id that does not exist in HELLO_VACUOUS / TCB_UNTESTED.
"""
import json, os, re, sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from check import GATED  # noqa: E402

ROOT = os.path.normpath(os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", ".."))
GENERAL = "proofs/BeamcProofs/Top/General.lean"
MACHEV = "proofs/BeamcProofs/Sim/MachEv.lean"
SB = "proofs/scoreboard"

# id -> (first words of the text it was given for, verdict, note). The words pin the verdict to the
# text: a changed conjunct loses its verdict (--check fails) until it is looked at again.
# What a `probe:` verdict may cite besides check.py's GATED clauses, and where a failure of it is red.
CHECKS = {  # name: (what runs it, which must be in the tree; where it is red)
    "linkimage": (["tools/machev-probe/linkimage.py", "tools/machev-probe/linkrest-a64.sh"], "machev-probe CI (xrun.sh, exit 4; AArch64: the job linkrest-aarch64)"),
    "linkdata": (["tools/machev-probe/linkdata.py"], "machev-probe CI (xrun.sh, exit 4); on a certified image twin.sh twinlit: V5 runs it, the station health check, daily; red goes to the lead"),
    "linkrest": (["tools/machev-probe/linkrest.py", "tools/machev-probe/linkrest-a64.sh"], "machev-probe CI (xrun.sh, exit 4; AArch64: the job linkrest-aarch64)"),
    "inflate_differential_tests": (["crates/beamc-driver/tests/inflate_differential_tests.rs"], "cargo test in CI"),
    "rt_calls": (["crates/beamrt/src/rt_calls/tests.rs"], "cargo test in CI, x86-64 and AArch64"),
    "crossing": (["tools/machev-probe/crossing.sh", "tools/machev-probe/crossing.py", "tools/machev-probe/crossing.c"], "machev-probe CI (exit 4); AArch64: the job linkrest-aarch64"),
    "instance_ends": (["crates/beamrt/src/rt_calls/tests.rs"], "cargo test in CI (the_instance_ends_only_where_listed), x86-64 and AArch64"),
    "entry_ends": (["crates/beamrt/src/scheduler.rs"], "cargo test in CI (a_compiled_entry_ends_as_it_returned, compiled_non_value_with_no_class_exits_normal), x86-64 and AArch64"),
    "runtime_atoms": (["crates/beamrt/src/atom.rs"], "cargo test in CI (runtime_model_atoms_agree_with_the_program_table), x86-64 and AArch64"),
    "oracle_world_tests": (["crates/beamc-driver/tests/oracle_world_tests.rs"], "cargo test in CI"),
    "early_drain": (["crates/beamc-driver/tests/e2e_beamrt_tests.rs"], "cargo test in CI (e2e_admitted_builtins_answer_the_same_after_an_early_drain), x86-64 and AArch64"),
    "grow_thunk": (["crates/beamrt/src/asm_ctx.rs"], "cargo test in CI (grow_thunk_meets_the_lean_contract), x86-64 and AArch64"),
    "refsem-check": (["scripts/refsem-check.sh"], "V5 runs it, the station health check, daily when its inputs changed; red goes to the lead"),
    "image-check": (["crates/beamc-driver/tests/image_read_tests.rs", "scripts/image-check.sh"], "cargo test in CI; the Lean half V5's station health check"),
    "orch-glue": (["scripts/orch-glue-check.py"], "machev-probe CI, its own step"),
    "kernel-recheck": (["proofs/scripts/kernel-recheck.py"], "V5 runs it, the station health check, daily; red goes to the lead"),
}

VERDICTS = {
    "LoadsImage.coherent": ("model.Coherent", "hv:F0-ONE-PROCESS",
        "TCB-ORACLE single process: fs.py on hello88 counts 313 messages / 54 exit signals into 47 processes"),
    "LoadsImage.interned": ("model.InternedAtomsAgree", "probe:runtime_atoms,linkimage",
        "runtime_model_atoms_agree_with_the_program_table: each of the nine atoms of RuntimeAtomsAgree, interned by name, gets the program table's id when the table has the name and one past the table when not; `names`: linkimage's atom clause, the names beamrt registered are the object's beamc_atom_table in order, at the first entry and at the exit"),
    "LoadsImage.booting": ("model.BootsAtExports", "untested:U-LOAD-ENTRY", "xprobe.py / xcheck.py in CI (OTP boot, 47 entries; xuser.erl 7): noExit, the exact stackLo / stackTop, world and the heap clauses (args, entered_valid, fresh, offMem, literalsMem, offSep, binsMem, binsSep, xsep, youngHp) and entered_fresh (MsgQueue.peeked) on every entry, an undecided one a probe error; mailbox by a MsgQueue walk on every entry, held 47 / 7, failed 0, undecided 0, unread 0, non-empty 5 / 4 (messages 5 / 10, read all); both lanes in one walk: at xuser's request 4 a PRIO request (sent to the server's own EEP-76 priority alias) and three ORD requests are queued, read PRIO then ORD and taken in that order; the gate fails an empty run and a run without both lanes (closes U-LOAD-WORLD-MAILBOX). An entry whose arity the symbols do not give, or a closure argument whose image row cannot be decided, fails the run. ExportBoot.nonempty on a sample: xspawn.py, a spawn for every arity 0..255. The same on AArch64 (linkrest-a64.sh, the job linkrest-aarch64). Not measured on a certified image, which has no local fun today: that the runtime builds none of another program; there it ends the instance instead (certified.rs gate_local_fun, cargo test in CI)"),
    "LoadsImage.marks": ("model.MarksRuntime", "probe:crossing,instance_ends,entry_ends,grow_thunk,rt_calls",
        "x86-64 and AArch64, whole runs of hello88 (the production build; no certified image is measured), xuser and xspawn, every thread: Q1, compiled code is left only by a relocated call or jump to its symbol, or by a `ret` to the landing, and makes no system call; it is entered only by beamrt's two entry call instructions (beamrt_process_trampoline's is allowed, but these runs never took it) and by the return of this process's own call to where that call returns, so control goes to beamrt for a process at these places only (crossing); what another thread writes to the process's memory meanwhile crossing does not see, that is PROC-FRAME. Q2, the landing: crossing, and entry_ends, how a value, each class of exception, a pending exit and an exit already set end the process. Q4, crossing, and instance_ends, the fixed list of the places that end the instance; when one may is FAILSTOP-SCOPE. Q5, grow_thunk (stack_exhausted) and rt_calls an_exit_taken_in_a_call_ends_the_process_there, a_pending_exit_stays. Not in it: an end of the instance that another process, a thread or a signal from outside causes while this one is in compiled code; the model has one process (F0-ONE-PROCESS, PROC-TERMINATION, FAILSTOP-SCOPE). Which event a call stands for: the row's own clauses"),
    "LoadsImage.loads": ("model.link.names = obj.atoms", "probe:linkimage",
        "linkimage.py in CI (OTP boot, 15,598 names) and on the certified twinlit image: beamrt's registered program names are the object's beamc_atom_table, in order, at the first entry and at the exit"),
    "LoadsImage.bifTable": ("Sim.BeamToSsa.LiftVisibleExports.BifFirstExactN", "hv:APPLY-NIF-FIRST",
        "nifbt.py (DWARF runtime, hello88): 19 resolve_mfa_impl -> call_nif_xregs_ref before the BIF"),
    "LoadsImage.thunkReturn": ("thunkRet", "untested:U-RT-CALLS", "every runtime call's whole contract (ThunkReturnX86 / A64): RowSat, listed here clause by clause, and at each return the pc, the registers and the events against the model's (C1-C3 read the pc, SP, ctx and the CSRs), no mark of a return at a thunk, an end only where MachEv has one, always a next step: the marks are LoadsImage.marks', the rest is read by nothing"),
    "LoadsImage.arrivals": ("model.runtime.ArrivalsOk", "probe:early_drain,rt_calls", "fetchLocal: early_drain, the run-twice differential over all ADMITTED rows (#2064); F1 (#2056) sees no fetch_signals inside any admitted call on sfrows / hello88, but the scheduler's while a builtin that yields part-way is switched out; exitFetched: rt_calls an_exit_that_has_arrived_is_what_the_next_fetch_brings: from a link, a linked port, directly, by an alias, `kill` and any other reason, behind a message and before a second exit, trapping exits or not; signals of another node are not among them"),
    "LoadsImage.linkData": ("model.LinkData obj", "probe:linkdata",
        "linkdata.py in CI on the OTP boot: 12,317 literal symbols, 144,879 area words, 0 mismatches; the certified image is twin.sh twinlit's, V5's station health check, daily when its inputs changed (first green run main 21058fe07, 12-22); by hand before (12-21, main 99a6e652 + #1919 + #1957): gate pass, beamc_lit_n .rodata 1 / .bss 1 and both area symbols agree, 0 mismatches (closes LINK-DATA-PROBE)"),
    "LoadsImage.litLoaded": ("∀ v, obj.litProg = some v → LitValue.LitAreaLoaded", "probe:linkdata",
        "linkdata.py in CI on the OTP boot: 12,317 literal symbols, 144,879 area words, 0 mismatches; the headline's loader field for TCB row LIT-AREA-LOADED (#2029); the certified image is twin.sh twinlit's, V5's station health check, daily when its inputs changed (first green run main 21058fe07, 12-22); by hand before (12-21): read-only 8 / storage 2 words, 0 mismatches (closes LIT-AREA-LOADED-CERT)"),
    "LoadsImage.lambdas": ("literals.lambda = obj.lambdaCode", "untested:U-RT-FUN-ROWS",
        "C16 / C17 image index: a local closure's descriptor (code word, module, index, num_free) is the row of the executable's own local fun table at its x-entry, and its arity the parameters of the x-entry's symbol less num_free, on every closure sfrows makes or applies (C16 74/74, C17 140/140) and on sfxx with --packed (1,522 rows, 12 repeat (mod_atom, new_index); C16 208/208, C17 248/248, 0 funidx-undecided; xxrun.sh fails on funidx-undecided). A certified image has no local fun row today (META-LOAD)"),
    "RowSem.yield.1": ("tr = [.evYield]", "probe:rt_calls", "crates/beamrt/src/rt_calls/tests.rs yielding_does_nothing_else: the real thunk, called in a process of a real scheduler, has exactly the events the row says (one slice given up)"),
    "RowSem.yield.2": ("w₁ = s.proc.world", "probe:rt_calls", "the same test: nothing another process, a port or a later question can tell has changed, resources and time aside (rt_calls.rs says which); w₁ = w alone holds of any run for a World chosen after it, so this stronger statement is what is judged"),
    "RowSem.raise.1": ("tr = []", "probe:rt_calls", "crates/beamrt/src/rt_calls/tests.rs raise_does_nothing_else: the real thunk, called in a process of a real scheduler, has exactly the events the row says (none)"),
    "RowSem.raise.2": ("w₁ = s.proc.world", "probe:rt_calls", "the same test: nothing another process, a port or a later question can tell has changed, resources and time aside (rt_calls.rs says which); w₁ = w alone holds of any run for a World chosen after it, so this stronger statement is what is judged"),
    "RowSem.raise.3": ("s'.m.regs arch.retReg = theNonValue", "probe:C6", ""),
    "RowSem.raise.4": ("(if arch.arg s.m 1 = 0", "probe:C6", "class / reason / trace words against the arguments"),
    "RowSem.raise.4.then": ("ctxWord abi s' .excClass = ctxWord abi s .excClass", "probe:C6", ""),
    "RowSem.raise.4.else": ("ctxWord abi s' .excClass = arch.arg s.m 1", "probe:C6", ""),
    "RowSem.makeFun.1": ("tr = []", "probe:rt_calls", "crates/beamrt/src/rt_calls/tests.rs make_fun_does_nothing_else: the real thunk, called in a process of a real scheduler, has exactly the events the row says (none)"),
    "RowSem.makeFun.2": ("w₁ = s.proc.world", "probe:rt_calls", "the same test: nothing another process, a port or a later question can tell has changed, resources and time aside (rt_calls.rs says which); w₁ = w alone holds of any run for a World chosen after it, so this stronger statement is what is judged"),
    "RowSem.makeFun.3": ("∃ f index caps, prog.funcAt", "probe:C16", "C16 decodes every capture of the new cell and judges its FullRepr on hello88: 216 captures, all FullRepr (main 6a9c7958), a capture without one red (C16 caps FullRepr); the cell itself as before (code = x-entry, arity / num_free, module and index, OffSeparated)"),
    "RowSem.applyFun.1": ("FullRepr (heapView arch prog s) (arch.arg s.m 1) fv", "probe:C17", "C17 judges the applied fun's FullRepr, captures included, on hello88: 246 captures, all FullRepr, c17-fun-no-repr-row-not-covered 0 (main 6a9c7958); a fun, capture or argument without one is red (C17 applyFun fun FullRepr / C17 caps / args FullRepr)"),
    "RowSem.applyFun.2": ("(arch.arg s.m 2).toNat = vals.length", "probe:C17", ""),
    "RowSem.applyFun.3": ("vals.length ≤ abi.xMax", "probe:C17", "arguments past x15 read through ctx.x_extra (c17-xextra); past CTX_X_MAX_ARGS red (C17 applyFun arity past xMax); captures written past x15 go to ctx.x_extra (bufWrites, c17-xextra-write); export-fun arguments past x15 rooted by the MFA loop (c17-export-xextra)"),
    "RowSem.applyFun.4": ("ArgsRepr (heapView arch prog s)", "probe:C17", "C17 judges each of x0..x(arity-1) FullRepr on hello88: 421 arguments, all FullRepr (main 6a9c7958), an argument without one red (C17 args FullRepr)"),
    "RowSem.applyFun.5": ("match fv with | .fn (.local m index arity) caps", "see:RowSem.applyFun.5.event,resolveLocal.1,resolveMfa.1,resolveMfa.2,resolveMfa.3", "a local closure, badarity, badfun and system_limit, their result, registers and exception words: C17; an exported fun of the right arity is the MFA loop"),
    "RowSem.applyFun.5.event": ("tr = []; w₁ = s.proc.world; tr = []; w₁ = s.proc.world in: ", "probe:rt_calls", "crates/beamrt/src/rt_calls/tests.rs apply_fun_does_nothing_else: the real thunk, called in a process of a real scheduler, has exactly the events the row says (none) and changes nothing: a closure, a wrong arity, more than 256 arguments and captures, no fun, an export of another arity"),
    "RowSem.bifDirect.1": ("prog.bifOfKey", "probe:C35", "On any image (CI: sfrows, x86-64 and AArch64) a direct call's key (the whole register) whose id is no row of direct_bif.rs, or whose module atom is not that row's, is red, none may be undecided. That the row's function name is an atom of the image is red on a certified image only: the runtime goes by the id, and sfrows calls =:=/2 without its atom. That image is twin.sh twinbif's (one direct call), V5's station health check, daily when its inputs changed (first green run main 275ed084c, 12-23)"),
    "RowSem.bifDirect.2": ("2 + arity ≤ arch.cArgs.length", "probe:C9", "C9 direct arity: ctx, the key and the arguments fit the C argument registers at every direct call (sfrows 308); hello88: at most 3 arguments (BIFDIRECT-ARGS-4 measured)"),
    "RowSem.bifDirect.3": ("F0BifCall", "probe:C35", "the by-name half only (F0Builtin; the argument-row half, F0ArgCall = ARG_ADMITTED, is covered by unit tests, beamc-core mach_verify/linear/tests.rs arg_admitted_rows and beamrt certified.rs argument_rows_match_their_patterns, #1772, not probed): on a certified image (twin.sh twinbif, one direct call, erlang:monotonic_time/1) a direct call of a builtin outside ADMITTED is red: V5's station health check, daily when its inputs changed (first green run main 275ed084c, 12-23). That no certified program makes such a call is the checker's gate; the image CI probes is not certified and makes some"),
    "RowSem.bifDirect.4": ("ArgsRepr", "probe:C9", "C9 args FullRepr: every argument by arity (rdx, rcx, r8) at every direct call; at a call of an admitted builtin none may be unread (sfrows); hello88, by hand: 2367 calls, all FullRepr"),
    "RowSem.bifDirect.5": ("runtime.bifStep", "probe:oracle_world_tests,rt_calls", "the oracle's answer and world: oracle_world_tests compares beamrt with OTP 29.1.2 on every ADMITTED builtin, as a call, a tail call and an apply, optimized and not, the answer and what can be observed afterwards (what differs by design is named in TCB-ORACLE; a certified image's load_nif/2 is tested by beamrt alone); the event: rt_calls builtins_answer_through_the_thunks, the builtin's own and no other, for every ADMITTED builtin that compiled code can call directly"),
    "RowSem.bifDirect.6": ("match outcome with", "probe:C9,oracle_world_tests,rt_calls", "the result's and the reason's representation: C9 (hello88, by hand: 2367 calls, all FullRepr); which value or exception: oracle_world_tests; that the thunk puts it into the return register, or the non-value there and class and reason into ctx: rt_calls builtins_answer_through_the_thunks. The trace is not compared: the model has it erased (abiReal's traceRepr)"),
    "RowSem.prim.1": ("tr = []", "probe:rt_calls", "crates/beamrt/src/rt_calls/tests.rs handler_primitives_do_nothing_else: the real thunk, called in a process of a real scheduler for GetException and for ReRaise (P2; the four P3 map primitives 8/11/12/13 are not yet probed here and are covered under RowSem.prim.3 / U-RT-EXC-PRIMS), has exactly the events the row says (none)"),
    "RowSem.prim.2": ("w₁ = s.proc.world", "probe:rt_calls", "the same test (GetException and ReRaise only; the four P3 map primitives 8/11/12/13 are not yet probed here): nothing another process, a port or a later question can tell has changed"),
    "RowSem.prim.3": ("((prog.primOf (arch.arg s.m 1).toNat = some primGetException", "untested:U-RT-EXC-PRIMS", "GetException and ReRaise are covered by C37 on sfrows (x86-64) and rt_calls (both architectures); the four P3 map primitives (HasMapFields 8, MapGetElements 11, MapPutAssoc 12, MapPutExact 13) call evalMapPrim (their proc'/tr' binders are existential; RowSem.prim.1/.2 pin tr = [] and w₁ = s.proc.world) and are not yet probed by machev-probe (registered under U-RT-EXC-PRIMS, fail closed); OP_NIF_START (49, nargs = 3) carries the same NIF-first clause nifLoadedAt as resolveMfa.1 (ROW-APPLY-NIF)"),
    "RowSem.bsStartMatch.1": ("tr = []", "probe:rt_calls", "crates/beamrt/src/rt_calls/tests.rs:2077: beamrt_bs_start_match_thunk called via quiet() asserts events == []"),
    "RowSem.bsStartMatch.2": ("w₁ = s.proc.world", "probe:rt_calls", "crates/beamrt/src/rt_calls/tests.rs:2077: beamrt_bs_start_match_thunk called via quiet() asserts changed == [] (world unchanged)"),
    "RowSem.bsStartMatch.3": ("(arch.arg s.m 1).toNat % 8 = 0", "untested:U-RT-CALLS", "V2 BsWeb PR 2: BsMatchState 32B frame slot argument is 8-byte aligned; enforced by mach.rs BinaryMatchBase StackSlot"),
    "RowSem.bsStartMatch.4": ("(s.m.regs arch.spReg).toNat ≤ (arch.arg s.m 1).toNat", "untested:U-RT-CALLS", "V2 BsWeb PR 2: BsMatchState 32B frame slot lies at or above SP; enforced by mach.rs BinaryMatchBase StackSlot"),
    "RowSem.bsStartMatch.5": ("(arch.arg s.m 1).toNat + 32 +", "untested:U-RT-CALLS", "V2 BsWeb PR 2: BsMatchState 32B frame slot lies strictly below callee CSR save area and entrySlot; enforced by mach.rs BinaryMatchBase StackSlot"),
    "RowSem.bsStartMatch.6": ("(∃ v, FullRepr (heapView arch prog s) (arch.arg s.m 2) v)", "untested:U-RT-CALLS", "V2 BsWeb PR 3: operand term passed to beamrt_bs_start_match_thunk is FullRepr"),
    "RowSem.bsStartMatch.7": ("(s'.m.regs arch.retReg = atomTrue ∨ s'.m.regs arch.retReg = atomFalse)", "probe:rt_calls", "rt_calls bs_start_match_accepts_match_ctx asserts both true and false returns (also checked by C38 bsmatch.py)"),
    "RowSem.bsStartMatch.8": ("(s'.m.regs arch.retReg = atomTrue →", "probe:rt_calls", "rt_calls bs_start_match_accepts_match_ctx asserts offset=24 <= end=48 on true return (also checked by C38 bsmatch.py)"),
    "RowSem.bsStartMatch.9": ("(s'.m.regs arch.retReg = atomFalse →", "probe:rt_calls", "rt_calls bs_start_match_accepts_match_ctx asserts non-bitstring input returns false and leaves ms unchanged"),
    "RowSem.bsMatch.1": ("tr = []", "probe:rt_calls", "crates/beamrt/src/rt_calls/tests.rs:2078: beamrt_bs_match_thunk called via quiet() asserts events == []"),
    "RowSem.bsMatch.2": ("w₁ = s.proc.world", "probe:rt_calls", "crates/beamrt/src/rt_calls/tests.rs:2078: beamrt_bs_match_thunk called via quiet() asserts changed == [] (world unchanged)"),
    "RowSem.bsMatch.3": ("(arch.arg s.m 1).toNat % 8 = 0", "untested:U-RT-CALLS", "V2 BsWeb PR 3: BsMatchState 32B frame slot argument is 8-byte aligned; enforced by mach.rs BinaryMatchBase StackSlot"),
    "RowSem.bsMatch.4": ("(s.m.regs arch.spReg).toNat ≤ (arch.arg s.m 1).toNat", "untested:U-RT-CALLS", "V2 BsWeb PR 3: BsMatchState 32B frame slot lies at or above SP; enforced by mach.rs BinaryMatchBase StackSlot"),
    "RowSem.bsMatch.5": ("(arch.arg s.m 1).toNat + 32 +", "untested:U-RT-CALLS", "V2 BsWeb PR 3: BsMatchState 32B frame slot lies strictly below callee CSR save area and entrySlot; enforced by mach.rs BinaryMatchBase StackSlot"),
    "RowSem.bsMatch.6": ("(s'.m.regs arch.retReg = theNonValue ∨", "untested:U-RT-CALLS", "V2 BsWeb PR 3: beamrt_bs_match_thunk returns THE_NON_VALUE on failure or a FullRepr term on success"),
    "RowSem.bsMatch.7": ("(let ms := arch.arg s.m 1", "untested:U-RT-CALLS", "checked by non-gated C38 (bsmatch.py): ms.offset <= ms.end on success and offset unchanged on THE_NON_VALUE"),
    "RowSem.recvPeek.1": ("runtime.Fetches s.proc.pid s.proc.world msgs none wE", "probe:rt_calls", "crates/beamrt/src/rt_calls/tests.rs an_arrival_is_all_that_looking_and_waiting_bring: ordinary messages, one or several, are taken in their order by a look that finds nothing and stay where they are when there is one to look at; a priority message is taken in both cases; one to an alias that is no more is dropped; an exit exits immediately after fetch_signals (#2649); nothing else changes"),
    "RowSem.recvPeek.2": ("runtime.look wE s.proc.pid = some ([], w₁)", "untested:U-RT-CALLS", "the look is not observed: no probe orders the fetches of a slice against RecvPeek"),
    "RowSem.recvPeek.3": ("List.Forall₂ (fun w (m : Bool × FullVal) => FullRepr", "probe:C34,rt_calls", "crates/beamrt/src/rt_calls/tests.rs an_arrival_is_all_that_looking_and_waiting_bring: what arrives is the terms that were sent, a tuple with a binary and a binary among them, each on the lane it was sent on (x86-64 and AArch64). C34 (x86-64 and AArch64): that the messages before them stay, and how many come on each lane"),
    "RowSem.recvPeek.4": ("let mbA := s.proc.mbox.arrive ws", "probe:C34,rt_calls", "the queue with the arrivals, the peeked word, the pending exit: C34 on sfrecv and rt_calls, both on x86-64 and AArch64, looking_and_waiting_do_nothing_else and an_arrival_is_all_that_looking_and_waiting_bring, an exit that arrives while there is a message to look at among them; with none the process ends in the call (an_exit_taken_in_a_call_ends_the_process_there)"),
    "RowSem.recvPeek.4.event": ("tr = [] in: ", "probe:rt_calls", "crates/beamrt/src/rt_calls/tests.rs looking_and_waiting_do_nothing_else, an_arrival_is_all_that_looking_and_waiting_bring: the real thunk has no event, with nothing there, with a message on either lane, with several that arrive, with a priority one, and with an exit that arrives while there is one to look at"),
    "RowSem.recvNext.1": ("tr = []", "probe:rt_calls", "crates/beamrt/src/rt_calls/tests.rs receiving_does_nothing_else: the real thunk, called in a process of a real scheduler with a message looked at, has exactly the events the row says (none)"),
    "RowSem.recvNext.2": ("w₁ = s.proc.world", "probe:rt_calls", "the same test: only the scan of the mailbox moves, and the timer of the receive runs on"),
    "RowSem.recvNext.3": ("s'.proc.mbox = s.proc.mbox.advance", "probe:C34,rt_calls", "C34 on sfrecv and rt_calls (both architectures) receiving_does_nothing_else: the cursor of the message's own lane goes one further, the other lane's and the markers stay, and with nothing looked at nothing moves"),
    "RowSem.recvNext.4": ("s'.proc.pendingExit = s.proc.pendingExit", "probe:C34,rt_calls", "C34 on sfrecv and rt_calls (both architectures): receiving_does_nothing_else with none pending, a_pending_exit_stays with one"),
    "RowSem.recvNext.5": ("s'.m.regs arch.retReg = 0", "probe:C34,rt_calls", "receiving_does_nothing_else compares the returned 0 (a_pending_exit_stays does not read it)"),
    "RowSem.recvRemove.1": ("w₁ = s.proc.world", "untested:U-RT-CALLS", "the world is not observed. rt_calls receiving_does_nothing_else sees the call disarm the receive's timer; the row leaves the world as it is all the same, because the timer shows in a world only through Runtime.expired, which is asked only in the world a wait's poll leaves (TCB-ORACLE)"),
    "RowSem.recvRemove.2": ("s'.proc.pendingExit = s.proc.pendingExit", "probe:C34,rt_calls", "as RowSem.recvNext.4"),
    "RowSem.recvRemove.3": ("match s.proc.mbox.remove with", "probe:C34,rt_calls", "C34 on sfrecv (both architectures), the first message and one from the middle; rt_calls (both architectures) receiving_does_nothing_else: the word returned is the one looked at, the queue is without it, both cursors are back at the start, the markers stay; with nothing looked at THE_NON_VALUE and nothing moves"),
    "RowSem.recvRemove.3.event": ("tr = [.evRecv s.proc.pid v]; tr = [] in: ", "probe:rt_calls", "crates/beamrt/src/rt_calls/tests.rs receiving_does_nothing_else: the real thunk has exactly the events the row says: one evRecv, of the message removed, on either lane; none with no message looked at"),
    "RowSem.recvWait.1": ("(arch.arg s.m 1 = theNonValue ∧ duration = none", "probe:B1,C34,rt_calls", "what the timeout says shows in how the wait ends. rt_calls (both architectures): a_wait_polls_again_as_it_was_asked, THE_NON_VALUE and `infinity` set no timer, a time is over no earlier than it says and is not counted anew at a poll; looking_and_waiting_do_nothing_else, 0 does not wait. C34 (both architectures): a wait that is over had a finite one; B1: every poll has the call's. Not reached: a word that is no term other than THE_NON_VALUE; a term that is no timeout, of which the clause says nothing"),
    "RowSem.recvWait.2": ("∃ msgs wE ws, runtime.Fetches", "probe:B1,C34,rt_calls", "rt_calls (both architectures): the poll a wait without a scan begins with suspends with a message there, with no time left and with a timer that is over, and what was there then does not end the wait (a_new_wait_with_no_time_left_suspends_once, a_timer_that_is_over_goes_before_a_message); at any other poll the four ends of a wait, a timeout of 0, the time over, a message that came since, a message that comes meanwhile, with the queue, the cursors, the answer and the slices given up, for a wait after a scan and one without. C34 (both architectures): the queue and the answer on sfrecv, and a wait that no look preceded and that ends was suspended before; B1 (x86-64): one fetch and one slice given up for each poll that blocks, the poll's arguments kept. Not entered with an exit pending: the clause then has no successor"),
    "RowSem.recvWait.2.event": ("w₁ = wE; tr = []; w₁ = wE; tr = [.evYield]; w₁ = w; tr = [.evYield]; (runtime.expired w₁ s.proc.pid); tr = [.evYield]; tr = []; tr = [.evYield] in: ", "untested:U-RT-CALLS", "two parts are read by nothing: that a poll with a timeout other than 0 is a look of the oracle (Runtime.look, TCB-ORACLE), and the evYield of the poll that answers a timeout, where beamrt gives up no slice (eraseInternalEvents takes the event out). The rest is measured: crates/beamrt/src/rt_calls/tests.rs, the same tests: no event where a message or a timeout of 0 ends the wait at once (a wait of 0 without a scan before it takes the message that waits, too), the slice given up once where it waits, and nothing changed but the messages taken and the wait's own state, for a wait that a message ends too (its sender ends, its timer runs on); the poll's one fetch is B1's (x86-64); Runtime.expired is the wait's own answer, and a wait whose timer is over gives it at every poll but the one it begins with, a new message or not (a_timer_that_is_over_goes_before_a_message); with an exit to take the process ends there and the row has no successor; the arm of a process that never looks again stands for no poll"),
    "RowSem.send.1": ("FullRepr (heapView arch prog s) (arch.arg s.m 1) dest", "probe:C9", "C9 args FullRepr: the destination and the message at every return of beamrt_send_thunk (sfrows, x86-64), none may be unread; on hello88 it is only counted, and some sends there are undecided"),
    "RowSem.send.2": ("FullRepr (heapView arch prog s) (arch.arg s.m 2) msg", "probe:C9", "the same"),
    "RowSem.send.3": ("runtime.send s.proc.world s.proc.pid dest msg", "untested:U-RT-CALLS", "beamrt send against Runtime.send"),
    "RowSem.send.4": ("match outcome with | .returned _ => tr = [.evSend", "probe:rt_calls", "crates/beamrt/src/rt_calls/tests.rs send_sends_and_does_nothing_else: the returned word is the message; for a name nobody has the word is THE_NON_VALUE, and ctx has error, badarg and no trace but the raw one of the call itself"),
    "RowSem.send.4.event": ("tr = [.evSend s.proc.pid dest msg]; tr = [] in: ", "probe:rt_calls", "crates/beamrt/src/rt_calls/tests.rs send_sends_and_does_nothing_else: one send with its destination and its message, to a live process (whose mailbox is read), a dead one, a registered name, {Name, Node} on this node whether or not somebody has the name, an alias, a port and itself, none when it raises badarg; no send to another node"),
    "RowSem.applyMfa.packed.1": ("unpack (arch.arg s.m 1)", "probe:C26", "a wrong module, function or arity names no export and no builtin, and C26 then requires error:undef, which the call does not answer (sfrows 4,070 packed calls; the answers of the 4,024 to a builtin outside ADMITTED are not compared)"),
    "RowSem.applyMfa.packed.2": ("if arity < abi.xMax then", "see:RowSem.applyMfa.packed.2.then,RowSem.applyMfa.packed.2.else", "hello88: at most 4 arguments (C9, APPLY-ARGS-XREGS measured), sfrows none past x15; 17 and 20 arguments by C25 on sfxx (xxrun.sh), all below xMax"),
    "RowSem.applyMfa.packed.2.then": ("resolveMfa arch abi prog runtime exportOf", "see:resolveMfa.1,resolveMfa.2,resolveMfa.3", "the MFA loop's own clauses"),
    "RowSem.applyMfa.packed.2.else": ("tr = [] ∧ w₁ = s.proc.world", "model", "dead on a certified image: a certified packed call has arity ≤ xRegs < xMax (TailMfaRowOk.xlt, decide on abiReal), so no hello88 run takes this branch; C26 (1) checks it word by word should one occur (0 on sfrows / sfxx)"),
    "RowSem.applyMfa.packed.2.else.event": ("tr = []; w₁ = s.proc.world in: ", "model", "dead on a certified image, as the arm"),
    "RowSem.applyMfa.terms.1": ("FullRepr (heapView arch prog s) (arch.arg s.m 1) vm", "probe:C26", "C26 (2): the probe decodes M at every CallRt ApplyMfa call (a non-atom M is badarg)"),
    "RowSem.applyMfa.terms.2": ("FullRepr (heapView arch prog s) (arch.arg s.m 2) vf", "probe:C26", "the badarg arm compares a non-atom F; an atom F is the MFA loop's"),
    "RowSem.applyMfa.terms.3": ("match vm, vf with", "see:RowSem.applyMfa.terms.3.event,resolveMfa.1,resolveMfa.2,resolveMfa.3,resolveUnwrapped.1", "the badarg and undef arms' result and exception words: C26, in resolve_call's order (sfrows 9 calls, sfxx 181); the last arm is the MFA loop, or what erlang:apply/2,3 unwraps to (its NIF clause: resolveVals.1)"),
    "RowSem.applyMfa.terms.3.event": ("tr = []; w₁ = s.proc.world; tr = []; w₁ = s.proc.world in: ", "probe:rt_calls", "crates/beamrt/src/rt_calls/tests.rs apply_mfa_does_nothing_else: the real thunk, called in a process of a real scheduler, has exactly the events the row says (none) and changes nothing: badarg for a module or function that is no atom, undef"),
    "resolveMfa.1": ("runtime.nifLoaded", "hv:APPLY-NIF-FIRST", "the resolver's order: a NIF first (ROW-APPLY-NIF)"),
    "resolveMfa.2": ("¬ (prog.atomName modAtom = \"erlang\"", "probe:C35", "on a certified image (twin.sh twinlit, one packed call, erlang:halt/2) erlang:apply/2,3 at the resolver is red: V5's station health check, daily when its inputs changed (first green run with it main a2a07ed8c, 12-23). The image CI probes is not certified and makes such calls; the dynamic source (ApplyMfa) has no such call on a certified one, for the cut checker refuses a count of 2 or 3 (segprod::apply_mfa_tail), and cutrt.py fails a program in which C26 counts one; an export fun called through ApplyFun is not admitted there: admitting it reopens this clause"),
    "resolveMfa.3": ("if F0Builtin", "see:resolveMfa.3.then,resolveMfa.3.else", ""),
    "resolveMfa.3.then": ("∃ vals outcome", "probe:C9,oracle_world_tests,rt_calls", "the arguments by arity (x_extra included) and the result's representation: C9 (hello88, by hand: 635 calls, all FullRepr); which value or exception: oracle_world_tests (its apply form); that the thunk puts it into x0 with beamc_xret returned, or 0 with class and reason in ctx: rt_calls builtins_answer_through_the_thunks. The trace is not compared: the model has it erased (abiReal's traceRepr)"),
    "resolveMfa.3.then.event": ("(outcome, w₁, tr) in: ", "probe:oracle_world_tests,rt_calls", "the builtin's answer and world as bifDirect.5; the event: rt_calls builtins_answer_through_the_thunks, through ApplyMfa, on every ADMITTED builtin"),
    "resolveMfa.3.else": ("match exportOf", "probe:C17,C25,C26", "both arms: some = the export's x-entry, by its symbol and by the address in its own row of the image's export table (exporttab.py checks every row against the executable's symbols), with x0..x(A-1) unchanged (C17 / C26 export entry, sfxx 124 dynamic calls; the packed source on sfxx 79, entry and all 1,463 arguments; no packed call of 16 arguments or fewer enters an export there), none = 0 with error:undef word by word (C26 against the image's export table and beamrt's builtin indexes: the dynamic source 4 times on sfrows / sfxx, the packed source 0 times, pack_apply_mfa packs only immediate operands; 10 builtin modules counted whole, an over-approximation)"),
    "resolveMfa.3.else.event": ("tr = []; w₁ = s.proc.world; tr = []; w₁ = s.proc.world in: ", "probe:rt_calls", "crates/beamrt/src/rt_calls/tests.rs apply_mfa_does_nothing_else, packed_apply_does_nothing_else and apply_fun_does_nothing_else (an export fun of its own arity): the real thunk, called in a process of a real scheduler, has exactly the events the row says (none) and changes nothing: an export found, none, from all three callers"),
    "resolveLocal.1": ("if arity = vals.length then", "probe:C17", "called through ApplyFun: a closure's x-entry, captures and arguments, badarity and system_limit. Through erlang:apply/2 the same comparisons, as C26 (resolveUnwrapped.1)"),
    "resolveLocal.1.event": ("tr = []; w₁ = s.proc.world; tr = []; w₁ = s.proc.world; tr = []; w₁ = s.proc.world in: ", "probe:rt_calls", "crates/beamrt/src/rt_calls/tests.rs apply_fun_does_nothing_else: a closure, a wrong arity, more than 256 arguments and captures"),
    "resolveVals.1": ("runtime.nifLoaded", "hv:APPLY-NIF-FIRST", "as resolveMfa.1"),
    "resolveVals.2": ("if F0Builtin", "see:resolveVals.2.then,resolveVals.2.else", ""),
    "resolveVals.2.then": ("∃ outcome", "probe:C26,oracle_world_tests,rt_calls", "C26 unwrap_check: an admitted builtin is answered through beamc_xret, or 0 with its exception (sfrows unwrap_rows, which compares each result with the one OTP gives, four of them after the builtin was switched out); which value: oracle_world_tests; the word and the exception in ctx: rt_calls apply_mfa_unwraps_and_does_nothing_else"),
    "resolveVals.2.then.event": ("(outcome, w₁, tr) in: ", "probe:oracle_world_tests,rt_calls", "the builtin's answer and world as bifDirect.5; the event: rt_calls apply_mfa_unwraps_and_does_nothing_else, one builtin that returns and one that raises, at one level and at two"),
    "resolveVals.2.else": ("match exportOf", "probe:C26", "unwrap_check with resolveMfa.3.else's comparisons: the export's x-entry by its symbol and its own row, the unwrapped arguments in the x registers (17 of them, too), and 0 with error:undef where the image's table has no row"),
    "resolveVals.2.else.event": ("tr = []; w₁ = s.proc.world; tr = []; w₁ = s.proc.world in: ", "probe:rt_calls", "crates/beamrt/src/rt_calls/tests.rs apply_mfa_unwraps_and_does_nothing_else: the real thunk has exactly the events the row says (none) and changes nothing: an export found, none"),
    "resolveUnwrapped.1": ("match u with | .call m f xs", "probe:C26", "unwrap_check walks the levels the probe read at the call and compares the answer: sfrows unwrap_rows has every case (check.py UNWRAP_CASES, each required): one level and up to three, exports, local funs with captures past x15, export funs, badarity, badfun, an M or F that is no atom, an improper list, 256, 1,023 and 1,024 arguments"),
    "resolveUnwrapped.1.event": ("tr = []; w₁ = s.proc.world in: ", "probe:rt_calls", "crates/beamrt/src/rt_calls/tests.rs apply_mfa_unwraps_and_does_nothing_else: each way an unwrapping fails has no event and changes nothing"),
    "RowSem.gcAlloc.1": ("tr = []", "probe:rt_calls", "crates/beamrt/src/rt_calls/tests.rs heap_allocation_does_nothing_else: the real thunk, called in a process of a real scheduler, has exactly the events the row says (none)"),
    "RowSem.gcAlloc.2": ("w₁ = s.proc.world", "probe:rt_calls", "the same test: nothing another process, a port or a later question can tell has changed, resources and time aside (rt_calls.rs says which); w₁ = w alone holds of any run for a World chosen after it, so this stronger statement is what is judged"),
    "RowSem.gcAlloc.3": ("(s'.m.regs arch.heapReg).toNat + 8 * (arch.arg s.m 1).toNat", "probe:C23", "heap_top + 8·words <= heap_limit at every beamrt_gc_alloc_thunk return (sfrows, hello88)"),
    "RowSem.termCmp.1": ("tr = []", "probe:rt_calls", "crates/beamrt/src/rt_calls/tests.rs term_comparison_does_nothing_else: the real thunk, called in a process of a real scheduler, has exactly the events the row says (none)"),
    "RowSem.termCmp.2": ("w₁ = s.proc.world", "probe:rt_calls", "the same test: nothing another process, a port or a later question can tell has changed, resources and time aside (rt_calls.rs says which); w₁ = w alone holds of any run for a World chosen after it, so this stronger statement is what is judged"),
    "RowSem.termCmp.3": ("s'.m.regs arch.retReg = runtime.termCmpWord", "probe:C29", "the result word at every beamrt_bif_cmp_thunk return is termCmpCanon of compareTerm / exactEq's 0 / 1 on the operands where the model defines them (two maps included: exactEq on their entries, compareTerm 0 on equal ones), the values a witness termCmpWord returns (BIFCMP-ROW-TRUSTED (d))"),
    "RowSem.termCmp.4": ("∃ va vb, FullRepr", "probe:C29", "both operands' FullRepr at the call, and the result's sign / zero / canonical value against compareTerm (atom names from the linked table) or exactEq"),
    "RowSem.arith.1": ("tr = []", "probe:rt_calls", "crates/beamrt/src/rt_calls/tests.rs addition_and_subtraction_do_nothing_else: the real thunks of BifAdd and BifSub, called in a process of a real scheduler, have exactly the events the row says (none)"),
    "RowSem.arith.2": ("w₁ = s.proc.world", "probe:rt_calls", "the same test: nothing another process, a port or a later question can tell has changed, resources and time aside (rt_calls.rs says which); w₁ = w alone holds of any run for a World chosen after it, so this stronger statement is what is judged"),
    "RowSem.arith.3": ("∃ va vb, FullRepr", "probe:rt_calls", "the same test, on x86-64 and AArch64: every pair of 11 integers (both ends of a word's range, one past them, past 64 bits) gives the sum or difference i128 has, a word when it fits and a bignum when not; every pair of 10 numbers with a float among them (integers halfway between two floats and one past every float too) the IEEE result's bits, or error:badarith where it is not finite; an operand that is no number error:badarith; an integer past the bignum limit error:system_limit, each with THE_NON_VALUE. The operands are beamrt's own constructors'; no certified image calls the row (not admitted). C15 (off CI) compares the calls of sfrows spec_arith with Prim.eval itself"),
    "RowSem.grow.1": ("tr = []", "probe:rt_calls", "crates/beamrt/src/rt_calls/tests.rs grow_does_nothing_else: the real thunk, called in a process of a real scheduler, has exactly the events the row says (none)"),
    "RowSem.grow.2": ("w₁ = s.proc.world", "probe:rt_calls", "the same test: nothing another process, a port or a later question can tell has changed, resources and time aside (rt_calls.rs says which); w₁ = w alone holds of any run for a World chosen after it, so this stronger statement is what is judged"),
    "RowSem.grow.3": ("∃ frame", "probe:grow_thunk", "asm_ctx.rs grow_thunk_meets_the_lean_contract: the new limit leaves the frame, rounded up to 16, under the old one, and the guard over the stack's low end, for a selection of frame sizes, some on either side of a rounding step, up to the exact fit, both architectures; that the register holds the op's frame is the compiled prologue's, not read here"),
    "RowSat.1": ("(match row.resumes with", "probe:rt_calls", "crates/beamrt/src/rt_calls.rs call, on x86-64 and AArch64: every call of every row of entryOf that returns comes back to where it was made with the stack pointer and every word of the caller's stack as they were, a recvWait that polled again among them (.poll; a_wait_polls_again_as_it_was_asked, and B1 on x86-64). The callers have no roots: the root slots a collecting recvWait (.poll) may rewrite are not measured here (RT-COLLECT-DIFF). C1 reads the same on the probe's programs, report-only on x86-64 and a gate on AArch64. No row of entryOf is .restart"),
    "RowSat.2": ("s'.outcome = .running", "model", ""),
    "RowSat.3": ("s'.stackTop = s.stackTop", "probe:C33", "the process's stack_hi and stack_lo (the model's stackLo is stack_lo + 8 * CTX_X_EXTRA_COUNT) at the entry and the return of every probed call that returns, stack growths included, with SP between them, on x86-64 and AArch64; a restarting row (hibernate) is not seen"),
    "RowSat.4": ("s'.stackLo = s.stackLo", "probe:C33", "as RowSat.3"),
    "RowSat.5": ("s'.m.env = prog.consts s'.func", "model",
        "MState.env is MachConsts (prim ids, symbol addresses, div / float config): link-time constants in the code bytes, no register (the running code is the object's outside the relocation fields: linkimage.py; the fields: TCB-LINK)"),
    "RowSat.6": ("s'.m.flags = none", "model", ""),
    "RowSat.7": ("s'.m.mulOverflow = none", "model", ""),
    "RowSat.8": ("s'.m.xflags = none", "model", ""),
    "RowSat.9": ("s'.proc.ctxAddr = s.proc.ctxAddr", "probe:C2", ""),
    "RowSat.10": ("s'.m.regs arch.ctxReg = s.m.regs arch.ctxReg", "probe:C2", ""),
    "RowSat.11": ("(∀ r ∈ row.regsKept", "probe:C4", ""),
    "RowSat.12": ("(∀ f, CtxReal abi f", "probe:C5", ""),
    "RowSat.13": ("(row.resumes = .next → ∀ a, InStack", "untested:RT-COLLECT-DIFF", "of a caller without roots every word of the stack from its frame up is the same after each call of each row (rt_calls.rs call); of one with roots, that a collection writes their slots alone is read by C18 only, report-only on x86-64 and a gate on AArch64, not on the Spec rows"),
    "RowSat.14": ("(if row.collects then", "see:RowSat.14.then,RowSat.14.else", ""),
    "RowSat.14.then": ("((row.TouchesBuf abi s.m → XExtraSep abi prog s) → Relocated", "untested:RT-COLLECT-DIFF", "a collecting row, on x86-64 and AArch64: C8 / C10 / C21 read the roots, by content, and RelocFn, C5 the exception fields and the live x registers, C3 the other CSRs, C25 x_extra roots past x15 for applyMfaPacked, C36 the mailbox, the dictionary and the peers, each on the probe's programs; the roots of every frame; not the x_extra roots of rt.ApplyFun and rt.ApplyMfa but as C17 and C26 read an argument"),
    "RowSat.14.else": ("(∀ r ∈ arch.csrs, s'.m.regs r = s.m.regs r)", "probe:C28,rt_calls", "rt_calls (x86-64 and AArch64): every callee-saved register, where the young heap starts and every word of it, the dictionary, the links, monitors and mailbox, at every row that does not collect; the words of the old block and of the fragments, and the bytes of the off-heap binaries, a_call_that_does_not_collect_keeps_the_heap, at a call of each such row. C28 (x86-64): the whole heap view, on the probe's programs"),
    "RowSat.15": ("∃ w₁, RowSem.holds", "see:RowSem", "the row's own effect: RowSem.* above"),
    "RowSat.16": ("(if row.mayExhaust = true ∧ row.sem.ownsMailbox = false then", "hv:F0-ONE-PROCESS", "signals arrive during rows (fs.py); C12 exits set in fetch_signals; rows that own the mailbox (receive) state it in RowSem"),
    "RowSat.17": ("(s'.proc.pid = s.proc.pid ∧ ((s'.proc.pendingExit = s.proc.pendingExit", "probe:A1,C27,rt_calls", "the pid: C27 at the return of every probed call, on sfrows at every row it calls (x86-64), and rt_calls, whose snapshot has the id. The pending exit, by rt_calls (x86-64 and AArch64): a_pending_exit_stays, every row with mayExit = false leaves one that is pending as it is and brings none, and so do GcAlloc, MakeFun, ApplyFun, bifDirect, ApplyMfa and applyMfaPacked where they have no reason to collect, and RecvPeek with a message to look at; an_exit_taken_in_a_call_ends_the_process_there, every row with mayExit = true that takes an exit, by a signal or by max_heap_size, does not return, nor do Yield and RecvWait entered with one pending; no other call returns with one it had not, RecvPeek with a message to look at excepted, which the clause leaves out. A1, at the return of every probed call of any row but RecvPeek, whatever set the exit: entered with none, returned with none; so a builtin that sets one is seen (F1 and early_drain say that no admitted one takes a signal). Not reached: the system_limit exit of grow"),
    "RowSat.18": ("(Separated arch abi s → Separated arch abi s')", "probe:C20", "R-RT-SEPARATED: young, old, stack and ctx pairwise apart, and heap_limit + 2^31 <= 2^64, at every probed return (x86-64, CI of 12-24: run.sh 5,960 returns, xxrun.sh 6,295, 0 failures, 0 undecided); at entry the bound is read too, by xprobe.py (sep_limit_room)"),
    "RowSat.19": ("((row.TouchesBuf abi s.m → XExtraSep abi prog s) → OffInMem prog s", "probe:C20,C30,rt_calls", "rt_calls (x86-64 and AArch64): after every call, collecting or not, the old block and the fragments of the heap, of the overflow, of the survivors of a collection and of the queued messages lie apart from the young heap, the stack, ctx and the literal areas (there one that the test registers). The test collects before the call to have survivors; that a call's own collection leaves some is not asserted. C20 reads the old block at every probed return, C30 the fragments against the literal areas of the compiled image (both x86-64)"),
    "RowSat.20": ("((row.TouchesBuf abi s.m → XExtraSep abi prog s) → BinsInMem s", "untested:RT-COLLECT-DIFF", "C31: every off-heap binary the process reaches (the MSO walk) has its header and payload readable and apart from young / stack / ctx at every probed return, an embedded file's BlobOwner::Static binary among them (sfstatic); the payload's bytes are compared (C28) on non-collecting calls only"),
    "RowSat.21": ("(XExtraPlaced abi s → ∀ j, j < xExtraCap abi → row.bufWrites j = false", "probe:C22,C25,rt_calls", "the 240 words of x_extra: rt_calls (x86-64 and AArch64), the same after every call made through `quiet`, collecting or not, ApplyFun's left out, which writes its captures there; they hold numbers, no pointers. C22, the same across every probed call (sfrows, hello88; on AArch64 sfrows, sfrecv) of a row that neither writes there nor has roots there; C25 (x86-64 and AArch64), the packed ApplyMfa past x15, whose roots a collection may move: each still stands for its term. Not measured: roots there of rt.ApplyFun and rt.ApplyMfa but as C17 and C26 read an argument"),
    "RowSat.22": ("(XExtraSep abi prog s ∧ BinsSeparated abi s → XExtraSep abi prog s')", "probe:C20,C22,C30,C31", "ctx.x_extra = Process.stack_lo (so + 8·240 = stackLo) at entry and return of every probed call; the heap-side half of XExtraSep (off / literals / bins apart) is C20's blocks, C30's literal areas and C31's bins"),
    "RowSat.23": ("(XExtraPlaced abi s → XExtraPlaced abi s')", "probe:C20,C22", "the pin at the return; the young / ctx placement as C20"),
    "RowSat.24": ("HeapAlignKept arch s s'", "probe:C24", "HEAP-ALIGN: a heap register aligned at the call is aligned at the return"),
    "TCB.TCB-LINK": ("the system linker", "probe:linkimage,linkrest", "linkimage.py: beamc's object in the image (code, relocation targets, .rodata / .data.rel.ro and their pointers) and in the running process; linkrest.py: every input section the link map takes from libbeamrt.a, bytes and relocations, and what the process has of all that nothing may write. OTP boot in CI on x86-64 and AArch64; the certified twinlit image on x86-64 only (twin.sh, V5's station health check). Trusted by the row's own text: the host's libc, CRT objects, compiler runtime and dynamic loader, the link map where nothing betrays an omission, and what the linker makes itself"),
    "TCB.META-LOAD": ("ExportBoot.entered", "untested:U-LOAD-ENTRY", "xprobe.py / xcheck.py in CI, x86-64 and AArch64: noExit, the stack bounds, world, the heap clauses with xsep (ctx.x_extra the bottom of the reservation, the buffer apart from the rest), no message peeked (entered_fresh) and a non-empty mailbox (MsgQueue walk, PRIO and ORD lanes in the order the server takes them) on every entry, 0 failed / undecided (closes U-LOAD-WORLD-MAILBOX); every entry seen at beamrt_call_xentry comes from one of the three start paths. The constant area is as emitted (linkdata.py, x86-64 and AArch64). The row says more: that beamrt never builds a local fun of another program (a certified instance ends instead, certified.rs gate_local_fun, cargo test in CI), which builtins stand in for OTP's code (a certified image reaches neither today, see U-LOAD-ENTRY)"),
    "TCB.TCB-ORACLE": ("single-process semantics", "hv:F0-ONE-PROCESS", ""),
    "TCB.META-RT": ("NativeModel.abi / .runtime", "untested:U-RT-CALLS", "partly probed: C1-C12 on hello88"),
    "TCB.RT-COLLECT-CONTRACT": ("META-RT, Front B (b)", "untested:RT-COLLECT-DIFF", ""),
    "TCB.TCB-ISA": ("the Lean ISA models", "untested:U-ISA-REST", "no run-dependent behaviour of hello88"),
    "TCB.TCB-ORCH-FUNINDEX": ("the hand-written cross-slice wrapper", "probe:orch-glue", "scripts/orch-glue-check.py (CI): every definition of FunsExternal.lean is its own stage function's translation, called with its own arguments; besides, scripts/orch-check.sh, V5's station health check, daily when its inputs changed (first green run main a2a07ed8c, 12-23: 140 cases, 1,024 functions, 0 differences): the extracted compile_program_with run through it gives Rust's program, image and refusals"),
    "TCB.R-RT-ROW-DATA": ("META-RT, row family", "untested:U-RT-CALLS", "red: suspends (C11, and every row that says true seen switched out), fetch_local (F1), ctx_writes (C5), collects = false (C28), on sfrows and hello88, every admitted builtin called (halt/2 on sfrows: badarg and the instance's end); footprint and may_exit: rt_calls, on the calls it makes of each thunk row; of the builtins' rows: none"),
    "TCB.TCB-REFSEM": ("the reference semantics", "probe:refsem-check", "scripts/refsem-check.sh (SpecFuzz Prim.eval and diff_beam 3-way against OTP 29.1.2 with their known lists), V5's station health check, daily when its inputs changed: first green run main a2a07ed8c, 12-23; by hand before (first green main 35de4c77)"),
    "TCB.TCB-AENEAS": ("Charon / Aeneas extraction", "untested:U-AENEAS-BREADTH", ""),
    "TCB.TCB-LEAN": ("the Lean 4 kernel", "probe:kernel-recheck", "proofs/scripts/kernel-recheck.py: the headline's whole proof, down to Lean's and Mathlib's declarations, accepted by two kernels that are not Lean's C++ one (nanoda, con-ron); run daily by V5's station health check when the proofs changed; first green run main 45ad3c616 (12-22): 64126 records, 3 axioms. Not a run of hello88; both read leanexport's output"),
    "TCB.TCB-RT-INFLATE": ("beamrt's zlib decoding", "probe:inflate_differential_tests", "crates/beamc-driver/tests: each of beamrt's four decoding sites answers the core decoder's bytes on every zlib stream of the objects written for the test's programs (CI) and of the hello88 executable (BEAMC_INFLATE_IMAGE, run by hand)"),
    "TCB.N-CLOSED": ("in a process of a certified image", "untested:U-N-CLOSED", "no probe runs a certified hello88 (b1 no(binary))"),
    "TCB.LIT-AREA-LOADED": ("LIT-AREA-LOADED", "probe:linkdata", "linkdata.py in CI on the OTP boot: 12,317 literal symbols, 144,879 area words, 0 mismatches; the certified image is twin.sh twinlit's, V5's station health check, daily when its inputs changed (first green run main 21058fe07, 12-22); by hand before (12-21): gate pass, both areas word for word, 0 mismatches (closes LIT-AREA-LOADED-CERT)"),
    "TCB.R-RT-FETCH-LOCAL": ("TCB-ORACLE (V5 12-15", "probe:F1", "F1 (#2056) no fetch_signals inside any admitted call on sfrows / hello88, but the scheduler's while a builtin that yields part-way is switched out (at most one per context switch); run-twice differential e2e_admitted_builtins_answer_the_same_after_an_early_drain (#2064) over all ADMITTED rows"),
}


def read(rel):
    return open(os.path.join(ROOT, rel), encoding="utf-8").read().split("\n")


def one_line(s):
    return re.sub(r"\s+", " ", re.sub(r"--[^\n]*", "", s)).strip()


OPEN, CLOSE = "([{⟨", ")]}⟩"


TAIL = re.compile(r"\s*(if|match|∀|∃|fun|let)\b|\s*[∀∃λ]")


def split_top(s, sep="∧"):
    """`s` split at its top-level `∧`, by Lean's precedence: `∧` binds tighter than `→`, `↔` and `∨`,
    so a top-level one of those (before any tail below) makes the whole of `s` one assertion; a
    conjunct that starts with `if` / `match` / `∀` / `∃` / `fun` / `let` runs to the end (their scope
    does). Brackets are the only other structure read."""
    out, depth, cur, i = [], 0, "", 0
    tail = TAIL.match(s) is not None
    if tail:
        return [s.strip()]
    while i < len(s):
        c = s[i]
        if c in OPEN:
            depth += 1
        elif c in CLOSE:
            depth -= 1
        if depth == 0 and c in "→↔∨":
            return [s.strip()]
        if depth == 0 and s.startswith(sep, i):
            out.append(cur.strip()); cur = ""; i += len(sep)
            if TAIL.match(s[i:]):
                # the rest is one assertion, unless an implication / disjunction stands before it
                out.append(s[i:].strip()); return out
            continue
        cur += c; i += 1
    if cur.strip():
        out.append(cur.strip())
    return out


def strip_exists(s):
    m = re.match(r"∃\s+[^,]+,\s*(.*)$", s, re.S)
    return m.group(1) if m else s


def if_parts(s):
    """`if C then A else B` (at depth 0, possibly in one pair of parentheses) -> (A, B), else None."""
    t = s.strip()
    if t.startswith("(") and t.endswith(")"):
        t = t[1:-1].strip()
    if not t.startswith("if "):
        return None
    depth, th, el = 0, None, None
    for i, c in enumerate(t):
        if c in OPEN:
            depth += 1
        elif c in CLOSE:
            depth -= 1
        elif depth == 0 and th is None and t.startswith(" then", i):
            th = i
        elif depth == 0 and th is not None and el is None and t.startswith(" else", i):
            el = i
    if th is None or el is None:
        return None
    return t[th + 5:el].strip(), t[el + 5:].strip()


EVENT = re.compile(r"\btr = \[[^\]]*\]|w₁ = [\w.'₀-₉]+|\([^()]*\bw₁[^()]*\)"
                   r"|runtime\.(?:Drains|expired) [\w.₀-₉ ]*\bw₁[\w.₀-₉ ]*(?:= \w+)?")


def event_row(rid, src, text):
    """The trace and world clauses inside a conjunct (the arms of a `match` or `if`, under an `∃`): one
    more assertion, `<id>.event`, so that a probe of the rest of the conjunct does not pass for a probe
    of them. They are `tr = [..]`, `w₁ = ..`, an oracle's `(.., w₁, tr)`,
    and `runtime.Drains` / `runtime.expired` of `w₁`. Its text is all of them in
    order, so one added, taken out or changed loses the verdict."""
    clauses = [" ".join(c.split()) for c in EVENT.findall(text)]
    if not clauses or (TAIL.match(text) is None and len(re.split("∧", text)) == 1):
        return []  # none, or the conjunct is the clause itself
    return [(rid + ".event", src, "; ".join(clauses) + " in: " + text)]


# where a row hands its trace and world to another definition, whose clauses are listed there
SHARED = ("resolveMfa", "resolveLocal", "resolveVals", "resolveUnwrapped")
PASSED = re.compile(r"\b(%s|RowSem\.holds)\b[^∧]*?\btr w₁ s'" % "|".join(SHARED))


# a conjunct that is one fetch and nothing else: the world after it is what its verdict is about
FETCH = re.compile(r"runtime\.Fetches( [\w.₀-₉]+)* w₁")


def unread_event(text):
    """Whether a trace or a world is left in `text` once `EVENT`'s clauses and `PASSED` are out: a way to
    write one that `.event` does not find. Such a text cannot be probed, unless all of it is a `FETCH`."""
    return FETCH.fullmatch(text) is None and re.search(r"\btr\b|w₁", PASSED.sub("", EVENT.sub("", text))) is not None


def assertions():
    rows = []
    # LoadsImage fields
    g = read(GENERAL)
    start = next(i for i, l in enumerate(g) if "structure _root_.BeamcProofs.Top.NativeModel.LoadsImage" in l)
    i = start + 1
    while i < len(g) and not g[i].startswith(("/--", "theorem", "def", "abbrev")):
        m = re.match(r"  (\w+) : (.*)$", g[i])
        if m:
            rows.append(("LoadsImage." + m.group(1), "%s:%d" % (GENERAL, i + 1), m.group(2).strip()))
        i += 1
    # RowSem.holds branches
    mv = read(MACHEV)
    hs = next(i for i, l in enumerate(mv) if l.startswith("def RowSem.holds"))
    he = next(i for i in range(hs + 1, len(mv)) if mv[i].startswith(("/--", "def ", "theorem ")))
    branch, bline, buf = None, None, []
    def flush():
        if branch is None:
            return
        body = one_line("\n".join(buf))
        for k, c in enumerate(split_top(strip_exists(body)), 1):
            rid = "RowSem.%s.%d" % (branch, k)
            rows.append((rid, "%s:%d" % (MACHEV, bline + 1), c))
            ip = if_parts(c)
            for part, t in ((".then", ip[0]), (".else", ip[1])) if ip else (("", c),):
                src = "%s:%d" % (MACHEV, bline + 1)
                rows.extend([(rid + part, src, t)] * bool(part) + event_row(rid + part, src, t))
    for i in range(hs, he):
        m = re.match(r"  \| \.(\w+)(?:\s+\(?\.(\w+))?[^=]*=>\s*(.*)$", mv[i])
        if m:
            flush()
            # A constructor split by its first argument's constructor (`.applyMfa (.packed _)` /
            # `.applyMfa .terms`) gets one branch per case: `RowSem.applyMfa.packed.<i>`.
            name = m.group(1) + ("." + m.group(2) if m.group(2) else "")
            branch, bline, buf = name, i, [m.group(3)]
        elif branch is not None:
            buf.append(mv[i])
    flush()
    rows = [r for r in rows if not r[0].startswith("RowSem.unmodeled")]
    # what the apply rows share: the MFA loop (`RowSem.applyMfa` both sources, `RowSem.applyFun`'s export arm), a
    # local fun's entry (`applyFun`, `erlang:apply/2`), and what `erlang:apply/2,3` unwraps to. The top-level
    # conjuncts of each as for a branch; a body by cases (`| p => ..`) is one `match`, a nested `if` one assertion
    for fn in SHARED:
        rs = next(i for i, l in enumerate(mv) if re.match(r"def %s\b" % fn, l))
        rb = next(i for i in range(rs, len(mv)) if re.search(r"(:=( by)?|→ Prop)\s*$", mv[i]))
        re_ = next(i for i in range(rb + 1, len(mv)) if mv[i].startswith(("/--", "def ", "theorem ")))
        body = one_line("\n".join(mv[rb + 1:re_]))
        src = "%s:%d" % (MACHEV, rs + 1)
        for k, c in enumerate(split_top("match u with " + body if body.startswith("|") else body), 1):
            rid = "%s.%d" % (fn, k)
            rows.append((rid, src, c))
            ip = if_parts(c)
            if ip and ip[0].startswith("if "):
                ip = None
            for part, t in ((".then", ip[0]), (".else", ip[1])) if ip else (("", c),):
                rows.extend([(rid + part, src, t)] * bool(part) + event_row(rid + part, src, t))
    # RowSat conjuncts
    ss = next(i for i, l in enumerate(mv) if l.startswith("def RowSat"))
    se = next(i for i in range(ss + 1, len(mv)) if mv[i].startswith(("/--", "def ", "theorem ")))
    body_start = next(i for i in range(ss, se) if mv[i].rstrip().endswith(":= by") or re.match(r"\s+let k", mv[i]))
    body = one_line("\n".join(mv[body_start + 1:se]))
    k = 0
    for c in split_top(body):
        if c.startswith("∃ w₁,"):
            parts = split_top(strip_exists(c))
            rows.append(("RowSat.%d" % (k + 1), "%s:%d" % (MACHEV, ss + 1), "∃ w₁, " + parts[0])); k += 1
            for p in parts[1:]:
                rows.append(("RowSat.%d" % (k + 1), "%s:%d" % (MACHEV, ss + 1), p)); k += 1
        else:
            rows.append(("RowSat.%d" % (k + 1), "%s:%d" % (MACHEV, ss + 1), c)); k += 1
            ip = if_parts(c) if c.startswith("(if row.collects") else None
            if ip:
                rows += [("RowSat.%d%s" % (k, part), "%s:%d" % (MACHEV, ss + 1), t) for part, t in zip((".then", ".else"), ip)]
    # TCB rows
    for n, l in enumerate(read(SB + "/TCB.jsonl"), 1):
        if l.strip() and not l.startswith("#"):
            r = json.loads(l)
            rows.append(("TCB." + r[0], "%s/TCB.jsonl:%d" % (SB, n), r[1]))
    return rows


def ids_of(name):
    p = os.path.join(ROOT, SB, name)
    if not os.path.exists(p):
        return set()
    return {json.loads(l)[0] for l in open(p) if l.strip() and not l.startswith("#")}


def main():
    hv_ids, unt_ids = ids_of("HELLO_VACUOUS.jsonl"), ids_of("TCB_UNTESTED.jsonl")
    rows, out, bad, unreg = assertions(), [], [], []
    counts = {}
    for rid, src, text in rows:
        v = VERDICTS.get(rid)
        if v is None or not text.startswith(v[0]):
            verdict, note = "none", "no verdict for this text" if v else "new assertion"
            bad.append(rid)
        else:
            verdict, note = v[1], v[2]
            kind, _, ref = verdict.partition(":")
            if kind == "see" and not (set(ref.split(",")) <= VERDICTS.keys() - {rid} | {"RowSat", "RowSem"}):
                note = "cites %s, not all in VERDICTS" % ref
                bad.append(rid)
            if kind == "hv" and ref not in hv_ids or kind == "untested" and ref and ref not in unt_ids:
                note = "cites %s, not in %s" % (ref, "HELLO_VACUOUS" if kind == "hv" else "TCB_UNTESTED")
                bad.append(rid)
            if kind == "probe" and rid.startswith(("RowS",) + SHARED) and unread_event(text):
                note = "probed, but it has a trace or world clause that `.event` does not list"
                bad.append(rid)
            soft = [c for c in ref.split(",") if c not in GATED and not all(os.path.exists(os.path.join(ROOT, p)) for p in CHECKS.get(c, (["-"], ""))[0])] if kind == "probe" else []
            if soft:
                note = "cites %s, whose failure turns nothing red (check.py GATED, CHECKS)" % ", ".join(soft)
                bad.append(rid)
            if verdict == "untested":
                unreg.append(rid)
        counts[verdict.split(":")[0]] = counts.get(verdict.split(":")[0], 0) + 1
        out.append((rid, verdict, src, text[:160], note))
    # a verdict for an assertion that is no longer there (its text went, or its last event clause)
    unused = sorted(VERDICTS.keys() - {r[0] for r in rows})
    if "--tsv" in sys.argv:
        with open(sys.argv[sys.argv.index("--tsv") + 1], "w") as f:
            f.write("id\tverdict\tsource\ttext\tnote\n")
            for r in out:
                f.write("\t".join(r) + "\n")
    for r in out:
        print("%-28s %-34s %s  %s" % (r[0], r[1], r[2], r[3][:70]))
    print("\n%d assertions: %s" % (len(out), ", ".join("%s %d" % kv for kv in sorted(counts.items()))))
    print("unregistered (no probe, no TCB_UNTESTED row; hello-vacuous should count them): %s" % (", ".join(unreg) or "none"))
    if bad:
        print("no valid verdict: %s" % ", ".join(bad))
    if unused:
        print("a verdict for no assertion: %s" % ", ".join(unused))
    if "--check" in sys.argv and (bad or unused):
        sys.exit(1)


if __name__ == "__main__":
    main()
