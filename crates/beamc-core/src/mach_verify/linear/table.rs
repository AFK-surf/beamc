//! The F0 template table: the selection specification as data.
//!
//! One entry per SSA form. An entry is a short sequence of machine-op *patterns*; the
//! operands of the patterns are symbolic: `REDS`, `CTX`, `S0`, `S1`, `SP`, `A(i)` / `R(0)` /
//! `CRET` (the target's register roles), `FRAME` (the function's frame size), `LOC(v)` (the
//! validated regalloc location of SSA value `v`), `X(i)` (the `ctx` x-register file),
//! `ENC(c)` (the word representation of an SSA constant) and the SSA operands of the form.
//!
//! The only variable-length pattern is `Moves`: a run of plain data moves (`MovRR`, `MovRI`,
//! `Load` / `Store` on frame slots or `X(i)`, into allocatable, argument, return or `S0`/`S1`
//! registers only). The matcher executes such runs exactly on an abstract machine state
//! (values are SSA names, constant words, `CTX`, entry callee-saved words or a call result)
//! and the next synchronisation pattern (a call, a return, a tail jump, a block edge) states
//! what must hold. Every other pattern consumes exactly one op.
//!
//! An element may belong to an *optional group* (`When::Opt(side)`): the consecutive
//! elements with the same side condition are all present or all absent; absence is allowed
//! only when the side condition holds. Whether the group is present is decided by the op
//! kind at the cursor against the group's first pattern.
//!
//! The matcher (`matcher.rs`) is generic: it walks this table and never inspects which form
//! it is matching. Each entry carries one Lean template lemma; `render_table` prints the
//! table (patterns and obligations) from this data, which is the only copy. Common to every
//! call: inside the frame (x86-64 runtime helpers may run frameless), a valid safepoint whose
//! LowerRt entry is the owner's, every live GC value in a root, every root a term word;
//! afterwards caller-saved registers and `S0`/`S1` are unknown and `Term` values outside
//! roots are stale. Composition lemma: block-entry contracts `E(b)` at labels, `Moves`
//! executed exactly, cold fragments rejoining with a meet, internal `Jmp` chains walked,
//! every op consumed, machine safepoint indices a strictly increasing map onto LowerRt
//! entries.

use crate::mach::{Cond, RtSym};
use alloc::string::String;

/// One admitted builtin (`module:function/arity`).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Admitted {
    pub module: &'static str,
    pub function: &'static str,
    pub arity: usize,
}

/// Number of admitted builtins.
pub const ADMITTED_COUNT: usize = 5;

/// **The admitted builtins**, the one list (lead ruling: a whitelist; BIF model r3, A0): the
/// builtins certified code may call, the runtime gate's list (`R-RT-BIF-GATE`, beamrt reads it)
/// and, row for row, `proofs/BeamcProofs/Spec/F0Builtins.lean`'s `f0Builtins` (unit test
/// `f0_builtins_match_the_lean_spec`). Every row is an OTP 29 BIF (`f0_builtins_are_otp_bifs`).
/// Adding a builtin is adding a row here and in `f0Builtins`, with its model row.
pub const ADMITTED: [Admitted; ADMITTED_COUNT] = [
    Admitted { module: "erlang", function: "get_module_info", arity: 1 },
    Admitted { module: "erlang", function: "get_module_info", arity: 2 },
    Admitted { module: "erlang", function: "display", arity: 1 },
    Admitted { module: "erlang", function: "halt", arity: 2 },
    Admitted { module: "erlang", function: "load_nif", arity: 2 },
];

/// Does row `e` name `module:function/arity`?
fn admitted_row(e: Admitted, module: &str, function: &str, arity: usize) -> bool {
    e.arity == arity
        && crate::beam::keys::cmp_bytes(e.module.as_bytes(), module.as_bytes()) == 0
        && crate::beam::keys::cmp_bytes(e.function.as_bytes(), function.as_bytes()) == 0
}

/// Does row `index` of `ADMITTED` name `module:function/arity`?
fn admitted_at(index: usize, module: &str, function: &str, arity: usize) -> bool {
    admitted_row(ADMITTED[index], module, function, arity)
}

/// `module:function/arity` is an admitted builtin: a scan of `ADMITTED`.
pub fn f0_builtin(module: &str, function: &str, arity: usize) -> bool {
    let mut i = 0;
    loop {
        if i >= ADMITTED_COUNT {
            break false;
        }
        if admitted_at(i, module, function, arity) {
            break true;
        }
        i += 1;
    }
}

/// One argument position of an argument row ([`ARG_ADMITTED`]).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ArgPat {
    /// Any term.
    Any,
    /// `[]`.
    Nil,
    /// The atom of this name.
    Atom(&'static str),
    /// The calling process's own pid (`self()`).
    SelfPid,
    /// A 2-tuple whose first element is the atom of this name (`{Name, _}`).
    Pair(&'static str),
}

/// Most arguments an argument row constrains.
pub const ARG_PATS: usize = 2;

/// A builtin admitted for some arguments only (argument-level admission: row family §4/§6,
/// `Spec/F0Builtins.lean` "Closed-world loading"): the call runs when argument `i` matches
/// `pats[i]` for every `i < arity`, and is gated like any call outside [`ADMITTED`] otherwise.
/// Positions from `arity` on are `Any` and unused. The name is not on `ADMITTED` (name-level
/// admission would admit every argument), so `f0_builtin` does not change. One builtin may have
/// several rows: a call runs when one of them matches.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ArgAdmitted {
    pub module: &'static str,
    pub function: &'static str,
    pub arity: usize,
    pub pats: [ArgPat; ARG_PATS],
}

/// Number of argument rows.
pub const ARG_ADMITTED_COUNT: usize = 9;

/// **The argument-admitted builtins**, the one list (beamrt's gate reads it, `certified.rs`
/// `admitted_call`): exactly the argument shapes `hello`'s OTP boot (hello88, production build,
/// OTP 29.1.2 modules) calls them with, measured by an argument log of every call (family 10 of
/// the b3 gate log, main `85089a81`); calls per row in the PR. A shape the boot does not use is
/// not admitted.
/// * `erlang:finish_loading([])` (no module to finish: `ok`);
/// * `erlang:system_flag(system_logger, _)` (`logger_proxy`, the receiver its own pid or the
///   `logger` pid). The second argument is `Any`: `b_system_flag` (`system_logger::set`) checks
///   the receiver itself as OTP 29's `erlang:system_flag(system_logger, Logger)` does: `logger`,
///   `undefined` or a local pid is installed and the old receiver returned, any other term
///   raises `badarg`, an ordinary exception of the BIF row (`system_logger.rs:23-31`);
/// * `erlang:process_flag/2`: `trap_exit` `true`, `priority` `max` / `high`,
///   `message_queue_data` `off_heap`, `async_dist` `true`, `monitor_nodes` and
///   `{monitor_nodes, Opts}` `true`.
///
/// Not admitted (lead ruling 12-17 14:27): `os:set_signal(sigcont | sigwinch, handle)`, called
/// by `prim_tty_sighandler:init/1` inside `erl_signal_server`, which then receives the forwarded
/// OS signals: an arrival the caller caused, outside F0; it waits for F2's arrival model with the
/// port family (`PORT-FAMILY-F2`).
///
/// A row enters only with its Lean row semantics. The boot's other family-10 shapes enter with
/// their owners' rows (lead ruling 12-16 12:08): `process_info` of another process
/// (`ARG-ROW-PINFO-OTHER`, F2), the caller's own `registered_name` / `current_stacktrace`
/// (`ARG-ROW-PINFO-SELF`, `SelfPid` rows), `erts_internal:scheduler_wall_time(false)`
/// (`ARG-ROW-SWT-SUSPEND`); the three are rows of `proofs/scoreboard/SCOPE_REJECT.jsonl`. `SelfPid`
/// has no row today: it is for `ARG-ROW-PINFO-SELF`.
pub const ARG_ADMITTED: [ArgAdmitted; ARG_ADMITTED_COUNT] = [
    ArgAdmitted { module: "erlang", function: "finish_loading", arity: 1, pats: [ArgPat::Nil, ArgPat::Any] },
    ArgAdmitted { module: "erlang", function: "system_flag", arity: 2, pats: [ArgPat::Atom("system_logger"), ArgPat::Any] },
    ArgAdmitted { module: "erlang", function: "process_flag", arity: 2, pats: [ArgPat::Atom("trap_exit"), ArgPat::Atom("true")] },
    ArgAdmitted { module: "erlang", function: "process_flag", arity: 2, pats: [ArgPat::Atom("priority"), ArgPat::Atom("max")] },
    ArgAdmitted { module: "erlang", function: "process_flag", arity: 2, pats: [ArgPat::Atom("priority"), ArgPat::Atom("high")] },
    ArgAdmitted { module: "erlang", function: "process_flag", arity: 2, pats: [ArgPat::Atom("message_queue_data"), ArgPat::Atom("off_heap")] },
    ArgAdmitted { module: "erlang", function: "process_flag", arity: 2, pats: [ArgPat::Atom("async_dist"), ArgPat::Atom("true")] },
    ArgAdmitted { module: "erlang", function: "process_flag", arity: 2, pats: [ArgPat::Atom("monitor_nodes"), ArgPat::Atom("true")] },
    ArgAdmitted { module: "erlang", function: "process_flag", arity: 2, pats: [ArgPat::Pair("monitor_nodes"), ArgPat::Atom("true")] },
];

/// Does argument row `index` name `module:function/arity`?
pub fn arg_admitted_at(index: usize, module: &str, function: &str, arity: usize) -> bool {
    let e = ARG_ADMITTED[index];
    e.arity == arity
        && crate::beam::keys::cmp_bytes(e.module.as_bytes(), module.as_bytes()) == 0
        && crate::beam::keys::cmp_bytes(e.function.as_bytes(), function.as_bytes()) == 0
}

/// The index of the first argument row at or after `start` for `module:function/arity`, if
/// any: a scan of `ARG_ADMITTED` (a builtin may have several rows).
pub fn arg_row_from(module: &str, function: &str, arity: usize, start: usize) -> Option<usize> {
    let mut i = start;
    loop {
        if i >= ARG_ADMITTED_COUNT {
            break None;
        }
        if arg_admitted_at(i, module, function, arity) {
            break Some(i);
        }
        i += 1;
    }
}

/// SSA forms of the F0 fragment (plus the function entry and the out-of-line fragments a
/// form branches to).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Form {
    /// Function entry: optional stack check, frame, incoming-argument moves.
    Entry,
    /// `RedsCheck { cost }`, `cost <= 4095`.
    RedsCheck,
    /// `Line`: no code.
    Line,
    /// `ConstSmall` (`Term` / `I64`), `ConstAtom`, `ConstNil` (`Term`): `ENC(c)` may be
    /// materialised by any later `Moves` (or never).
    Const,
    /// `Return([v])`.
    Return,
    /// `TailCallBif` with a direct-BIF key that is not inlined.
    TailBifDirect,
    /// `TailCallBif` without a direct-BIF key: packed `ApplyMfa` resolve + indirect tail jump.
    TailMfa,
    /// `Raise { class, reason }`.
    Raise,
    /// `Jump { target, args }`.
    Jump,
    /// Cold fragment: stack growth.
    ColdGrow,
    /// Cold fragment: reduction-budget yield.
    ColdYield,
    /// Cold fragment: exception propagation (`THE_NON_VALUE` return).
    ColdPropagate,
    /// `TailCallDirect { callee, args }` to a boxed function: arguments into `A(i)`, frame
    /// left, `TailJmpFunc callee`. (The self call the selector compiles as a loop back to block
    /// 0, `Jmp 0`, is outside the table: `classify_tail_direct`.)
    TailDirect,
}

pub const FORM_COUNT: usize = 13;

pub fn form_index(f: Form) -> usize {
    match f {
        Form::Entry => 0,
        Form::RedsCheck => 1,
        Form::Line => 2,
        Form::Const => 3,
        Form::Return => 4,
        Form::TailBifDirect => 5,
        Form::TailMfa => 6,
        Form::Raise => 7,
        Form::Jump => 8,
        Form::ColdGrow => 9,
        Form::ColdYield => 10,
        Form::ColdPropagate => 11,
        Form::TailDirect => 12,
    }
}

pub fn form_label(i: usize) -> &'static str {
    match i {
        0 => "entry",
        1 => "reds_check",
        2 => "line",
        3 => "const",
        4 => "return",
        5 => "tail_bif_direct",
        6 => "tail_mfa",
        7 => "raise",
        8 => "jump",
        9 => "cold_grow",
        10 => "cold_yield",
        11 => "cold_propagate",
        _ => "tail_direct",
    }
}

/// Out-of-line fragments (laid out after the hot code, reached by a `Jcc` of a template).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Cold {
    Grow,
    Yield,
    Propagate,
}

/// Runtime thunks called with `CallFunc` (reserved function ids).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Thunk {
    /// `beamrt_call_bif_direct(ctx, key, a0, a1, a2)`: the BIF's result or `THE_NON_VALUE`
    /// (exception recorded) in `R(0)`.
    CallBifDirect,
    /// `beamrt_apply_mfa_packed(ctx, packed)`: the address to tail-jump to in `CRET` (an
    /// x-entry reading the `X(i)` arguments, or `beamc_xret` after a BIF wrote its result to
    /// `X(0)`), or 0 (exception recorded). The template reads no `X(i)` after the call.
    ApplyMfaPacked,
}

/// What must hold when a call executes (the runtime contract's precondition).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Sync {
    /// `A(0) = CTX`; roots of the owning `RedsCheck`'s safepoint.
    Yield,
    /// `A(0) = CTX`, `A(1) = class`, `A(2) ~ reason`; roots of the terminator's safepoint.
    Raise,
    /// `A(0) = CTX` (AArch64; implicit on x86-64), `A(1) = key`, `A(2 + i) ~ arg i`.
    BifDirect,
    /// `A(1) = mid | fid << 16 | arity << 32`, `X(i) ~ arg i`.
    Mfa,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Pat {
    /// A run of data moves, executed on the abstract state.
    Moves,
    /// `Lea S0, [SP - n]` with `n >= FRAME + slack`.
    ProbeLea,
    /// `Load S1, [CTX + STACK_LIMIT]`.
    ProbeLimit,
    /// `CmpRR S0, S1`.
    ProbeCmp,
    /// `Jcc cond, L` where `L` starts the cold fragment, matched right away.
    JccCold(Cond, Cold),
    /// `Label(L)`, `L` the label the cold fragment jumped back to; the state is the meet of
    /// the fall-through and the cold state.
    Rejoin,
    /// `FrameEnter { FRAME }`.
    FrameEnter,
    /// `FrameExit { FRAME }` (restores the saved callee-saved registers).
    FrameExit,
    /// `AluRI Sub REDS, cost` (`cost <= 4095`).
    RedsSub,
    /// `CallRt { sym, safepoint of the owner }`.
    CallRt(RtSym, Sync),
    /// `CallFunc { thunk, safepoint of the owner }`.
    CallThunk(Thunk, Sync),
    /// `CmpRI CRET, 0`.
    CmpCretZero,
    /// `GrowStack { g }`, `g >= FRAME`: preserves `A(*)`, `X(*)`, `CTX` and callee-saved.
    GrowStack,
    /// `Jmp L` back into the hot code (ends a cold fragment).
    JmpRejoin,
    /// `Ret` with `R(0) ~ v` (the form's returned operand).
    RetOperand,
    /// `Ret` with `R(0)` = the result of the form's call.
    RetResult,
    /// `Ret` with `R(0) = THE_NON_VALUE` (an exception is propagating).
    RetNonValue,
    /// `TailJmpInd CRET` with `CRET` = the resolved entry and `X(i) ~ arg i`.
    TailJmpIndResult,
    /// `TailJmpFunc callee` with `A(i) ~ arg i`, `CTX` pinned, the frame left and the unsaved
    /// callee-saved registers intact.
    TailJmpFunc,
    /// The block edge of a `Jump` (or of a self tail call, to block 0): `Jmp target`, or
    /// fall-through into the target's code.
    Edge,
    /// `Trap`s after an unconditional transfer (straight-line-speculation barriers, dead).
    Barrier,
}

/// Side conditions under which an optional group may be absent.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Side {
    /// A leaf (no non-tail BEAM call) whose frame is at most `LEAF_MAX_FRAME_NO_GROW`.
    LeafFrame,
    /// The instruction is `RedsCheck { cost: 1 }` at (0, 0) of an acyclic, call-free
    /// function (it runs a bounded number of instructions: every CFG and call cycle stays
    /// charged).
    ElidableEntryReds,
}

/// When an element is present.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum When {
    Always,
    /// Iff `FRAME != 0` (a zero frame has no `FrameEnter` / `FrameExit`).
    Framed,
    /// Member of an optional group (see the module doc).
    Opt(Side),
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Elem {
    pub pat: Pat,
    pub when: When,
}

#[derive(Debug, Clone, Copy)]
pub struct Template {
    pub form: Form,
    pub elems: &'static [Elem],
    /// The template lemma's obligations (checked at the sync patterns), for the lemma list.
    pub note: &'static str,
}

const fn e(pat: Pat) -> Elem {
    Elem {
        pat,
        when: When::Always,
    }
}

const fn framed(pat: Pat) -> Elem {
    Elem {
        pat,
        when: When::Framed,
    }
}

const fn opt(side: Side, pat: Pat) -> Elem {
    Elem {
        pat,
        when: When::Opt(side),
    }
}

/// The table. Index = `form_index(form)`.
pub static TABLE: [Template; FORM_COUNT] = [
    Template {
        form: Form::Entry,
        elems: &[
            opt(Side::LeafFrame, Pat::ProbeLea),
            opt(Side::LeafFrame, Pat::ProbeLimit),
            opt(Side::LeafFrame, Pat::ProbeCmp),
            opt(Side::LeafFrame, Pat::JccCold(Cond::Ult, Cold::Grow)),
            opt(Side::LeafFrame, Pat::Rejoin),
            framed(Pat::FrameEnter),
            e(Pat::Moves),
        ],
        note: "from A(i) = param i, CSR(i) = entry words, CTX pinned",
    },
    Template {
        form: Form::RedsCheck,
        elems: &[
            e(Pat::Moves),
            opt(Side::ElidableEntryReds, Pat::RedsSub),
            opt(Side::ElidableEntryReds, Pat::JccCold(Cond::Le, Cold::Yield)),
            opt(Side::ElidableEntryReds, Pat::Rejoin),
        ],
        note: "decrement = cost (<= 4095); state after = meet(fall-through, cold)",
    },
    Template {
        form: Form::Line,
        elems: &[],
        note: "no code",
    },
    Template {
        form: Form::Const,
        elems: &[],
        note: "Imm(ENC c) ~ d; ENC: small c<<4|0xF, atom a<<6|0xB, nil 0x1B, I64 c",
    },
    Template {
        form: Form::Return,
        elems: &[
            e(Pat::Moves),
            framed(Pat::FrameExit),
            e(Pat::RetOperand),
            e(Pat::Barrier),
        ],
        note: "at Ret: R(0) ~ v, frame left, unsaved CSRs intact",
    },
    Template {
        form: Form::TailBifDirect,
        elems: &[
            e(Pat::Moves),
            e(Pat::CallThunk(Thunk::CallBifDirect, Sync::BifDirect)),
            framed(Pat::FrameExit),
            e(Pat::RetResult),
            e(Pat::Barrier),
        ],
        note: "at call: A(0)=CTX (AArch64), A(1)=key(m,f,n), A(2+i) ~ arg i, roots(b, term); at Ret: R(0) = result",
    },
    Template {
        form: Form::TailMfa,
        elems: &[
            e(Pat::Moves),
            e(Pat::CallThunk(Thunk::ApplyMfaPacked, Sync::Mfa)),
            e(Pat::CmpCretZero),
            e(Pat::JccCold(Cond::Eq, Cold::Propagate)),
            framed(Pat::FrameExit),
            e(Pat::TailJmpIndResult),
            e(Pat::Barrier),
        ],
        note: "at call: A(1)=packed(m,f,n), X(i) ~ arg i, roots; at jump: CRET = result, X(i) ~ arg i",
    },
    Template {
        form: Form::Raise,
        elems: &[
            e(Pat::Moves),
            e(Pat::CallRt(RtSym::Raise, Sync::Raise)),
            e(Pat::Moves),
            framed(Pat::FrameExit),
            e(Pat::RetNonValue),
            e(Pat::Barrier),
        ],
        note: "at call: A(0)=CTX, A(1)=class, A(2) ~ reason, roots; at Ret: R(0) = THE_NON_VALUE",
    },
    Template {
        form: Form::Jump,
        elems: &[e(Pat::Moves), e(Pat::Edge), e(Pat::Barrier)],
        note: "Jmp t, or fall into Label t (E(t)[params := args] holds), or into unlabelled single-entry t (params = args)",
    },
    Template {
        form: Form::ColdGrow,
        elems: &[e(Pat::GrowStack), e(Pat::JmpRejoin)],
        note: "A(*), X(*), CTX, CSRs preserved",
    },
    Template {
        form: Form::ColdYield,
        elems: &[
            e(Pat::Moves),
            e(Pat::CallRt(RtSym::Yield, Sync::Yield)),
            e(Pat::Moves),
            e(Pat::JmpRejoin),
        ],
        note: "at call: A(0)=CTX, roots of the RedsCheck",
    },
    Template {
        form: Form::ColdPropagate,
        elems: &[
            e(Pat::Moves),
            framed(Pat::FrameExit),
            e(Pat::RetNonValue),
            e(Pat::Barrier),
        ],
        note: "R(0) = THE_NON_VALUE",
    },
    Template {
        form: Form::TailDirect,
        elems: &[
            e(Pat::Moves),
            framed(Pat::FrameExit),
            e(Pat::TailJmpFunc),
            e(Pat::Barrier),
        ],
        note: "at jump: func = callee, A(i) ~ arg i (n <= #A), CTX pinned, frame left, unsaved CSRs intact",
    },
];

/// Frame slots the runtime row behind a call pattern writes (MachEv `writtenSlots`). Every
/// F0 row writes none: the matcher's post-call state (`clobber`) keeps every slot word that
/// is not a moved `Term` value, which is sound only under this precondition, so the matcher
/// rejects a call pattern whose row writes slots. Adding such a row means extending `clobber`.
pub fn call_written_slots(p: Pat) -> u32 {
    match p {
        Pat::CallRt(RtSym::Yield, _)
        | Pat::CallRt(RtSym::Raise, _)
        | Pat::CallThunk(Thunk::CallBifDirect, _)
        | Pat::CallThunk(Thunk::ApplyMfaPacked, _)
        | Pat::GrowStack => 0,
        // Any other runtime row is outside F0: unknown footprint.
        Pat::CallRt(_, _) => u32::MAX,
        _ => 0,
    }
}

pub fn cold_form(c: Cold) -> Form {
    match c {
        Cold::Grow => Form::ColdGrow,
        Cold::Yield => Form::ColdYield,
        Cold::Propagate => Form::ColdPropagate,
    }
}

fn pat_text(p: Pat) -> &'static str {
    match p {
        Pat::Moves => "Moves",
        Pat::ProbeLea => "Lea S0,[SP-n] (n >= FRAME+slack)",
        Pat::ProbeLimit => "Load S1,[CTX+STACK_LIMIT]",
        Pat::ProbeCmp => "CmpRR S0,S1",
        Pat::JccCold(Cond::Ult, _) => "Jcc Ult -> cold_grow",
        Pat::JccCold(Cond::Le, _) => "Jcc Le -> cold_yield",
        Pat::JccCold(_, _) => "Jcc Eq -> cold_propagate",
        Pat::Rejoin => "Label back",
        Pat::FrameEnter => "FrameEnter FRAME",
        Pat::FrameExit => "FrameExit FRAME",
        Pat::RedsSub => "AluRI Sub REDS,cost",
        Pat::CallRt(RtSym::Raise, _) => "CallRt Raise sp",
        Pat::CallRt(_, _) => "CallRt Yield sp",
        Pat::CallThunk(Thunk::CallBifDirect, _) => "CallFunc CallBifDirect sp",
        Pat::CallThunk(Thunk::ApplyMfaPacked, _) => "CallFunc ApplyMfaPacked sp",
        Pat::CmpCretZero => "CmpRI CRET,0",
        Pat::GrowStack => "GrowStack g (g >= FRAME)",
        Pat::JmpRejoin => "Jmp back",
        Pat::RetOperand => "Ret [R(0) ~ v]",
        Pat::RetResult => "Ret [R(0) = result]",
        Pat::RetNonValue => "Ret [R(0) = THE_NON_VALUE]",
        Pat::TailJmpIndResult => "TailJmpInd CRET",
        Pat::TailJmpFunc => "TailJmpFunc callee",
        Pat::Edge => "Edge",
        Pat::Barrier => "Trap*",
    }
}

fn side_text(s: Side) -> &'static str {
    match s {
        Side::LeafFrame => "leaf, FRAME <= 512",
        Side::ElidableEntryReds => "RedsCheck{1} at (0,0) of an acyclic call-free function",
    }
}

/// The table as text (one line per entry: patterns, then obligations): the Lean template
/// lemma list, generated from `TABLE`.
pub fn render_table() -> String {
    let mut out = String::new();
    let mut i = 0;
    while i < TABLE.len() {
        let t = &TABLE[i];
        out.push_str(form_label(form_index(t.form)));
        out.push_str(": ");
        if t.elems.is_empty() {
            out.push_str("(no code)");
        }
        let mut j = 0;
        let mut open: Option<Side> = None;
        while j < t.elems.len() {
            let el = t.elems[j];
            let side = match el.when {
                When::Opt(s) => Some(s),
                _ => None,
            };
            if side != open {
                if open.is_some() {
                    out.push_str("]?");
                }
                if j > 0 {
                    out.push_str("; ");
                }
                if let Some(s) = side {
                    out.push_str("[unless ");
                    out.push_str(side_text(s));
                    out.push_str(": ");
                }
                open = side;
            } else if j > 0 {
                out.push_str("; ");
            }
            out.push_str(pat_text(el.pat));
            if el.when == When::Framed {
                out.push_str(" (iff FRAME != 0)");
            }
            j += 1;
        }
        if open.is_some() {
            out.push_str("]?");
        }
        out.push_str("  |  ");
        out.push_str(t.note);
        out.push('\n');
        i += 1;
    }
    out
}
