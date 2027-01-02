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

use crate::abi_names::native_thunk::NativeThunk;
use crate::mach::{Cond, RtSym};
use alloc::string::String;

/// One admitted builtin (`module:function/arity`) and its columns: the BIF rows of the
/// runtime-entry table (`rt-row-family` v2.1 §1; the thunk rows are `RT_ENTRIES`). The columns
/// describe the builtin itself; what one call does is the thunk row's and the builtin row's
/// together (`call_collects`, `call_suspends`). Values not yet backed by a probe clause are the
/// conservative ones (`collects`, `may_exit` true; `footprint` the certified level), which only
/// weaken what the row promises.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Admitted {
    pub module: &'static str,
    pub function: &'static str,
    pub arity: usize,
    /// Source-level footprint mask (`FP_*`).
    pub footprint: u8,
    /// The builtin may collect (it allocates, or may).
    pub collects: bool,
    /// The builtin may give up the processor part-way and go on later (a trap: `EXC_TRAP`, reason
    /// `Y_YIELD`). An admitted row that says true depends on its arguments alone (`footprint` 0):
    /// what other processes do meanwhile changes neither its answer nor its world, so the call is one
    /// step and the signals the scheduler takes meanwhile are the row's own (`Runtime.Fetches`). An
    /// exit among them ends the process in the call. No admitted builtin waits (`EXC_WAIT`).
    pub suspends: bool,
    /// The builtin may leave a pending exit.
    pub may_exit: bool,
    /// `fetchLocal` (Front C, F2 step 5 FETCH-LOCAL): its answer and its world change do not
    /// depend on whether the process's inbound queue has been drained. An admitted row must say
    /// true (`process_info(self(), message_queue_len)` reads `mbox.len()`, `process_request.rs:371`; it is
    /// not admitted).
    pub fetch_local: bool,
}

/// Number of admitted builtins.
pub const ADMITTED_COUNT: usize = 269;

/// **The admitted builtins**, the one list (lead ruling: a whitelist; BIF model r3, A0): the
/// builtins certified code may call, the runtime gate's list (`R-RT-BIF-GATE`, beamrt reads it)
/// and, row for row, `proofs/BeamcProofs/Spec/F0Builtins.lean`'s `f0Builtins` (unit test
/// `f0_builtins_match_the_lean_spec`). Every row is an OTP 29 BIF (`f0_builtins_are_otp_bifs`).
/// Adding a builtin is adding a row here and in `f0Builtins`, with its model row.
pub const ADMITTED: [Admitted; ADMITTED_COUNT] = [
    // Reads the module table and builds the answer on the heap (`bif.rs` `b_get_module_info`).
    Admitted { module: "erlang", function: "get_module_info", arity: 1, footprint: FP_WORLD,
        collects: true, suspends: false, may_exit: true, fetch_local: true },
    Admitted { module: "erlang", function: "get_module_info", arity: 2, footprint: FP_WORLD,
        collects: true, suspends: false, may_exit: true, fetch_local: true },
    // Writes stdout (`b_display`).
    Admitted { module: "erlang", function: "display", arity: 1, footprint: FP_WORLD,
        collects: true, suspends: false, may_exit: true, fetch_local: true },
    // Ends the instance (`b_halt`, `std::process::exit`).
    Admitted { module: "erlang", function: "halt", arity: 2, footprint: FP_WORLD,
        collects: true, suspends: false, may_exit: true, fetch_local: true },
    // Closed-world NIF loading (`b_load_nif`).
    Admitted { module: "erlang", function: "load_nif", arity: 2, footprint: FP_WORLD,
        collects: true, suspends: false, may_exit: true, fetch_local: true },
    // Always raises `error:Reason` (`b_nif_error`); the raise allocates the BIF frame
    // (`attach_bif_stacktrace`), so it may collect. `may_exit` and the footprint are the
    // conservative values (it leaves no pending exit and touches no world state).
    Admitted { module: "erlang", function: "nif_error", arity: 1, footprint: FP_WORLD,
        collects: true, suspends: false, may_exit: true, fetch_local: true },
    // Tail-called BIFs of hello88 (`tail_bif_direct`, through `CallBifDirect`), the
    // conservative columns; RC's rt-rows audit in `F0Builtins.lean`.
    // Always raises `exit:Reason` in the caller, no exit signal (`b_exit1`).
    Admitted { module: "erlang", function: "exit", arity: 1, footprint: FP_WORLD,
        collects: true, suspends: false, may_exit: true, fetch_local: true },
    // Reads the monotonic clock, converted to the unit asked for (`b_monotonic_time`).
    Admitted { module: "erlang", function: "monotonic_time", arity: 1, footprint: FP_WORLD,
        collects: true, suspends: false, may_exit: true, fetch_local: true },
    // Reads the named-table registry (`ets_whereis`).
    Admitted { module: "ets", function: "whereis", arity: 1, footprint: FP_WORLD,
        collects: true, suspends: false, may_exit: true, fetch_local: true },
    // Checks the table and the flag, fixes nothing (`ets_safe_fixtable`).
    Admitted { module: "ets", function: "safe_fixtable", arity: 2, footprint: FP_WORLD,
        collects: true, suspends: false, may_exit: true, fetch_local: true },
    // Records a new alias on the calling process and returns its reference (`b_alias`,
    // `scheduler::alias`).
    Admitted { module: "erlang", function: "alias", arity: 1, footprint: FP_WORLD,
        collects: true, suspends: false, may_exit: true, fetch_local: true },
    // Reads the system clock, converted to the unit asked for (`b_system_time`).
    Admitted { module: "os", function: "system_time", arity: 1, footprint: FP_WORLD,
        collects: true, suspends: false, may_exit: true, fetch_local: true },
    // Builds the map without the key, `{badmap, M}` on a non-map (`b_maps_remove`).
    Admitted { module: "maps", function: "remove", arity: 2, footprint: FP_WORLD,
        collects: true, suspends: false, may_exit: true, fetch_local: true },
    // Writes an ETS table (`ets_insert`).
    Admitted { module: "ets", function: "insert", arity: 2, footprint: FP_WORLD,
        collects: true, suspends: false, may_exit: true, fetch_local: true },
    // Reads an ETS table, a boolean (`ets_member`).
    Admitted { module: "ets", function: "member", arity: 2, footprint: FP_WORLD,
        collects: true, suspends: false, may_exit: true, fetch_local: true },
    // Writes the persistent-term table (`pt_put`, `ets::pterm::put_term`).
    Admitted { module: "persistent_term", function: "put", arity: 2, footprint: FP_WORLD,
        collects: true, suspends: false, may_exit: true, fetch_local: true },
    // Copies of the objects under a key (`ets_lookup`).
    Admitted { module: "ets", function: "lookup", arity: 2, footprint: FP_WORLD,
        collects: true, suspends: false, may_exit: true, fetch_local: true },
    // A copy of one element of them (`ets_lookup_element`).
    Admitted { module: "ets", function: "lookup_element", arity: 3, footprint: FP_WORLD,
        collects: true, suspends: false, may_exit: true, fetch_local: true },
    // The stored value itself, borrowed, not a copy (`pt_get`, `ets::pterm::get_for_process`).
    Admitted { module: "persistent_term", function: "get", arity: 1, footprint: FP_WORLD,
        collects: true, suspends: false, may_exit: true, fetch_local: true },
    // The same, or its second argument (`pt_get`).
    Admitted { module: "persistent_term", function: "get", arity: 2, footprint: FP_WORLD,
        collects: true, suspends: false, may_exit: true, fetch_local: true },
    // Reads the registry of names: a pid, a port or `undefined` (`b_whereis`).
    Admitted { module: "erlang", function: "whereis", arity: 1, footprint: FP_WORLD,
        collects: true, suspends: false, may_exit: true, fetch_local: true },
    // Reads the calling process's own dictionary: the stored term itself, or `undefined` (`b_get1`).
    Admitted { module: "erlang", function: "get", arity: 1, footprint: FP_WORLD,
        collects: true, suspends: false, may_exit: true, fetch_local: true },
    // The name of this node (`b_node0`).
    Admitted { module: "erlang", function: "node", arity: 0, footprint: FP_WORLD,
        collects: true, suspends: false, may_exit: true, fetch_local: true },
    // The names of the connected nodes (`dist::control::nodes`).
    Admitted { module: "erlang", function: "nodes", arity: 0, footprint: FP_WORLD,
        collects: true, suspends: false, may_exit: true, fetch_local: true },
    // The node of a pid, a port or a reference (`b_node1`).
    Admitted { module: "erlang", function: "node", arity: 1, footprint: FP_WORLD,
        collects: true, suspends: false, may_exit: true, fetch_local: true },
    // Bitwise operations of two integers; `badarith`, `system_limit` (`bignum::bitop_terms`).
    Admitted { module: "erlang", function: "band", arity: 2, footprint: FP_WORLD,
        collects: true, suspends: false, may_exit: true, fetch_local: true },
    Admitted { module: "erlang", function: "bor", arity: 2, footprint: FP_WORLD,
        collects: true, suspends: false, may_exit: true, fetch_local: true },
    Admitted { module: "erlang", function: "bxor", arity: 2, footprint: FP_WORLD,
        collects: true, suspends: false, may_exit: true, fetch_local: true },
    // Raises `error:Reason` in the caller, by reference (`b_error`).
    Admitted { module: "erlang", function: "error", arity: 1, footprint: FP_WORLD,
        collects: true, suspends: false, may_exit: true, fetch_local: true },
    // The same, and builds the stack trace at once, with the `Args` given in its top frame and
    // the `error_info` of the options beside its location (`attach_bif_stacktrace`).
    Admitted { module: "erlang", function: "error", arity: 2, footprint: FP_WORLD,
        collects: true, suspends: false, may_exit: true, fetch_local: true },
    Admitted { module: "erlang", function: "error", arity: 3, footprint: FP_WORLD,
        collects: true, suspends: false, may_exit: true, fetch_local: true },
    // Raises `throw:Term` in the caller, by reference (`b_throw`).
    Admitted { module: "erlang", function: "throw", arity: 1, footprint: FP_WORLD,
        collects: true, suspends: false, may_exit: true, fetch_local: true },
    // The characters of the atom's name (`b_atom_to_list`).
    Admitted { module: "erlang", function: "atom_to_list", arity: 1, footprint: FP_WORLD,
        collects: true, suspends: false, may_exit: true, fetch_local: true },
    // Exact equality of two terms and its negation, a boolean (`term::eq_exact`; two equal words or
    // an immediate: decided in `beamrt_call_bif_direct` itself).
    Admitted { module: "erlang", function: "=:=", arity: 2, footprint: FP_WORLD,
        collects: true, suspends: false, may_exit: true, fetch_local: true },
    Admitted { module: "erlang", function: "=/=", arity: 2, footprint: FP_WORLD,
        collects: true, suspends: false, may_exit: true, fetch_local: true },
    // The builtins that yield part-way through a long list or a large integer: arguments alone, no
    // world. A copy of the left list in front of the right operand (`b_append`).
    Admitted { module: "erlang", function: "++", arity: 2, footprint: 0,
        collects: true, suspends: true, may_exit: true, fetch_local: true },
    // Whether an element is exactly equal (`b_member`).
    Admitted { module: "lists", function: "member", arity: 2, footprint: 0,
        collects: true, suspends: true, may_exit: true, fetch_local: true },
    // The list turned round in front of a tail (`b_reverse2`).
    Admitted { module: "lists", function: "reverse", arity: 2, footprint: 0,
        collects: true, suspends: true, may_exit: true, fetch_local: true },
    // The first tuple with an equal element at the position (`b_keyfind`).
    Admitted { module: "lists", function: "keyfind", arity: 3, footprint: 0,
        collects: true, suspends: true, may_exit: true, fetch_local: true },
    // The number of elements (`b_length`).
    Admitted { module: "erlang", function: "length", arity: 1, footprint: 0,
        collects: true, suspends: true, may_exit: true, fetch_local: true },
    // The decimal digits; of a large integer in steps (`b_integer_to_list`, `bignum::to_list`).
    Admitted { module: "erlang", function: "integer_to_list", arity: 1, footprint: 0,
        collects: true, suspends: true, may_exit: true, fetch_local: true },
    // The left list without the first equal element for each of the right one's (`b_subtract`).
    Admitted { module: "erlang", function: "--", arity: 2, footprint: 0,
        collects: true, suspends: true, may_exit: true, fetch_local: true },
    // The shifts (`b_bsl`, `b_bsr`) and the quotient (`b_div`); of large integers in steps (`bignum::arithmetic`).
    Admitted { module: "erlang", function: "bsl", arity: 2, footprint: 0,
        collects: true, suspends: true, may_exit: true, fetch_local: true },
    Admitted { module: "erlang", function: "bsr", arity: 2, footprint: 0,
        collects: true, suspends: true, may_exit: true, fetch_local: true },
    Admitted { module: "erlang", function: "div", arity: 2, footprint: 0,
        collects: true, suspends: true, may_exit: true, fetch_local: true },
    // The pairs of both maps, the right one's where a key is in both (`b_maps_merge`).
    Admitted { module: "maps", function: "merge", arity: 2, footprint: 0,
        collects: true, suspends: true, may_exit: true, fetch_local: true },
    // Whether `lists:keyfind/3` finds a tuple (`b_keymember`).
    Admitted { module: "lists", function: "keymember", arity: 3, footprint: 0,
        collects: true, suspends: true, may_exit: true, fetch_local: true },
    // Bytes to a list and back (`b_binary_to_list`, `b_list_to_binary`).
    Admitted { module: "erlang", function: "binary_to_list", arity: 1, footprint: 0,
        collects: true, suspends: true, may_exit: true, fetch_local: true },
    Admitted { module: "erlang", function: "list_to_binary", arity: 1, footprint: 0,
        collects: true, suspends: true, may_exit: true, fetch_local: true },
    // The head of a list, the word itself; `badarg` (`b_hd`, the thunk's own path).
    Admitted { module: "erlang", function: "hd", arity: 1, footprint: FP_WORLD,
        collects: true, suspends: false, may_exit: true, fetch_local: true },
    // The calling process's own pid (`b_self`, the thunk's own path).
    Admitted { module: "erlang", function: "self", arity: 0, footprint: FP_WORLD,
        collects: true, suspends: false, may_exit: true, fetch_local: true },
    // The atom of a list of characters, made if there is none (`b_list_to_atom`, `atom::try_intern`).
    Admitted { module: "erlang", function: "list_to_atom", arity: 1, footprint: FP_WORLD,
        collects: true, suspends: false, may_exit: true, fetch_local: true },
    // A question about the term alone (`b_is_atom`, `b_byte_size`).
    Admitted { module: "erlang", function: "is_atom", arity: 1, footprint: FP_WORLD,
        collects: true, suspends: false, may_exit: true, fetch_local: true },
    Admitted { module: "erlang", function: "byte_size", arity: 1, footprint: FP_WORLD,
        collects: true, suspends: false, may_exit: true, fetch_local: true },
    // The negated number and the difference (`neg`, `sub`); `badarith`, `system_limit`.
    Admitted { module: "erlang", function: "-", arity: 1, footprint: FP_WORLD,
        collects: true, suspends: false, may_exit: true, fetch_local: true },
    Admitted { module: "erlang", function: "-", arity: 2, footprint: FP_WORLD,
        collects: true, suspends: false, may_exit: true, fetch_local: true },
    // The digits of a float (`float_to_list`), and a small integer out of its digits, or `badarg` or `big` as an
    // answer (`binary_to_integer_small`).
    Admitted { module: "erlang", function: "float_to_list", arity: 1, footprint: FP_WORLD,
        collects: true, suspends: false, may_exit: true, fetch_local: true },
    Admitted { module: "erts_internal", function: "binary_to_integer", arity: 2, footprint: FP_WORLD,
        collects: true, suspends: false, may_exit: true, fetch_local: true },
    // A copy of the first key of an ETS table, and of the one after a key (`ets_first`, `ets_next`).
    Admitted { module: "ets", function: "first", arity: 1, footprint: FP_WORLD,
        collects: true, suspends: false, may_exit: true, fetch_local: true },
    Admitted { module: "ets", function: "next", arity: 2, footprint: FP_WORLD,
        collects: true, suspends: false, may_exit: true, fetch_local: true },
    // Take the objects under a key, or the equal ones, out of a table (`ets_delete`, `ets_delete_object`).
    Admitted { module: "ets", function: "delete", arity: 2, footprint: FP_WORLD,
        collects: true, suspends: false, may_exit: true, fetch_local: true },
    Admitted { module: "ets", function: "delete_object", arity: 2, footprint: FP_WORLD,
        collects: true, suspends: false, may_exit: true, fetch_local: true },
    // Makes a table of the calling process and returns its name or reference (`ets_new`).
    Admitted { module: "ets", function: "new", arity: 2, footprint: FP_WORLD,
        collects: true, suspends: false, may_exit: true, fetch_local: true },
    // A new reference (`b_make_ref`).
    Admitted { module: "erlang", function: "make_ref", arity: 0, footprint: FP_WORLD,
        collects: true, suspends: false, may_exit: true, fetch_local: true },
    // Six more that yield part-way, of their arguments alone: the remainder (`b_rem`; of large integers in steps).
    Admitted { module: "erlang", function: "rem", arity: 2, footprint: 0,
        collects: true, suspends: true, may_exit: true, fetch_local: true },
    // The bytes of a nested list of bytes and binaries; a binary is itself (`b_iolist_to_binary`).
    Admitted { module: "erlang", function: "iolist_to_binary", arity: 1, footprint: 0,
        collects: true, suspends: true, may_exit: true, fetch_local: true },
    // The digits in a base of 2 to 36 (`b_integer_to_list`, `bignum::to_list`).
    Admitted { module: "erlang", function: "integer_to_list", arity: 2, footprint: 0,
        collects: true, suspends: true, may_exit: true, fetch_local: true },
    // The keys of a map in the order it holds them, and a map of a list of pairs, a key's last (`b_maps_keys`, `b_maps_from_list`).
    Admitted { module: "maps", function: "keys", arity: 1, footprint: 0,
        collects: true, suspends: true, may_exit: true, fetch_local: true },
    Admitted { module: "maps", function: "from_list", arity: 1, footprint: 0,
        collects: true, suspends: true, may_exit: true, fetch_local: true },
    // `{value, Tuple}` for what `lists:keyfind/3` finds (`b_keysearch`).
    Admitted { module: "lists", function: "keysearch", arity: 3, footprint: 0,
        collects: true, suspends: true, may_exit: true, fetch_local: true },
    // Pure tuple and map reads, comparisons, and non-yielding map updates (thirteenth batch):
    Admitted { module: "erlang", function: "element", arity: 2, footprint: FP_WORLD,
        collects: true, suspends: false, may_exit: true, fetch_local: true },
    Admitted { module: "erlang", function: "map_get", arity: 2, footprint: FP_WORLD,
        collects: true, suspends: false, may_exit: true, fetch_local: true },
    Admitted { module: "erlang", function: ">=", arity: 2, footprint: FP_WORLD,
        collects: true, suspends: false, may_exit: true, fetch_local: true },
    Admitted { module: "maps", function: "find", arity: 2, footprint: FP_WORLD,
        collects: true, suspends: false, may_exit: true, fetch_local: true },
    Admitted { module: "erlang", function: "is_map_key", arity: 2, footprint: FP_WORLD,
        collects: true, suspends: false, may_exit: true, fetch_local: true },
    Admitted { module: "erlang", function: "map_size", arity: 1, footprint: FP_WORLD,
        collects: true, suspends: false, may_exit: true, fetch_local: true },
    Admitted { module: "maps", function: "put", arity: 3, footprint: FP_WORLD,
        collects: true, suspends: false, may_exit: true, fetch_local: true },
    Admitted { module: "erlang", function: "tuple_size", arity: 1, footprint: FP_WORLD,
        collects: true, suspends: false, may_exit: true, fetch_local: true },
    Admitted { module: "erlang", function: "max", arity: 2, footprint: FP_WORLD,
        collects: true, suspends: false, may_exit: true, fetch_local: true },
    Admitted { module: "erlang", function: "min", arity: 2, footprint: FP_WORLD,
        collects: true, suspends: false, may_exit: true, fetch_local: true },
    Admitted { module: "maps", function: "take", arity: 2, footprint: FP_WORLD,
        collects: true, suspends: false, may_exit: true, fetch_local: true },
    // Arithmetic, boolean, binary split, and ETS take (fourteenth batch; `*`/2 yields on bignums):
    Admitted { module: "erlang", function: "+", arity: 2, footprint: 0,
        collects: true, suspends: false, may_exit: true, fetch_local: true },
    Admitted { module: "erlang", function: "*", arity: 2, footprint: 0,
        collects: true, suspends: true, may_exit: true, fetch_local: true },
    Admitted { module: "erlang", function: "not", arity: 1, footprint: 0,
        collects: true, suspends: false, may_exit: true, fetch_local: true },
    Admitted { module: "erlang", function: "split_binary", arity: 2, footprint: 0,
        collects: true, suspends: false, may_exit: true, fetch_local: true },
    Admitted { module: "ets", function: "take", arity: 2, footprint: FP_WORLD,
        collects: true, suspends: false, may_exit: true, fetch_local: true },
    // Pure and bounded clock/ETS-read BIFs (fifteenth batch; zero `set_trap`):
    Admitted { module: "erlang", function: "abs", arity: 1, footprint: 0,
        collects: true, suspends: false, may_exit: true, fetch_local: true },
    Admitted { module: "erlang", function: "monotonic_time", arity: 0, footprint: FP_WORLD,
        collects: true, suspends: false, may_exit: true, fetch_local: true },
    Admitted { module: "ets", function: "info", arity: 2, footprint: FP_WORLD,
        collects: true, suspends: false, may_exit: true, fetch_local: true },
    Admitted { module: "erlang", function: "tl", arity: 1, footprint: 0,
        collects: true, suspends: false, may_exit: true, fetch_local: true },
    Admitted { module: "erlang", function: "bit_size", arity: 1, footprint: 0,
        collects: true, suspends: false, may_exit: true, fetch_local: true },
    Admitted { module: "erlang", function: "setelement", arity: 3, footprint: 0,
        collects: true, suspends: false, may_exit: true, fetch_local: true },
    Admitted { module: "maps", function: "is_key", arity: 2, footprint: 0,
        collects: true, suspends: false, may_exit: true, fetch_local: true },
    Admitted { module: "maps", function: "update", arity: 3, footprint: 0,
        collects: true, suspends: false, may_exit: true, fetch_local: true },
    // Pure and bounded bitwise, boolean, float/rounding, and size BIFs (sixteenth batch; zero `set_trap`):
    Admitted { module: "erlang", function: "bnot", arity: 1, footprint: 0,
        collects: true, suspends: false, may_exit: true, fetch_local: true },
    Admitted { module: "erlang", function: "and", arity: 2, footprint: 0,
        collects: true, suspends: false, may_exit: true, fetch_local: true },
    Admitted { module: "erlang", function: "or", arity: 2, footprint: 0,
        collects: true, suspends: false, may_exit: true, fetch_local: true },
    Admitted { module: "erlang", function: "xor", arity: 2, footprint: 0,
        collects: true, suspends: false, may_exit: true, fetch_local: true },
    Admitted { module: "erlang", function: "float", arity: 1, footprint: 0,
        collects: true, suspends: false, may_exit: true, fetch_local: true },
    Admitted { module: "erlang", function: "trunc", arity: 1, footprint: 0,
        collects: true, suspends: false, may_exit: true, fetch_local: true },
    Admitted { module: "erlang", function: "round", arity: 1, footprint: 0,
        collects: true, suspends: false, may_exit: true, fetch_local: true },
    Admitted { module: "erlang", function: "ceil", arity: 1, footprint: 0,
        collects: true, suspends: false, may_exit: true, fetch_local: true },
    Admitted { module: "erlang", function: "floor", arity: 1, footprint: 0,
        collects: true, suspends: false, may_exit: true, fetch_local: true },
    Admitted { module: "erlang", function: "size", arity: 1, footprint: 0,
        collects: true, suspends: false, may_exit: true, fetch_local: true },
    // Pure comparisons and type predicates (seventeenth batch; zero `set_trap`, never raise):
    Admitted { module: "erlang", function: "==", arity: 2, footprint: 0,
        collects: true, suspends: false, may_exit: true, fetch_local: true },
    Admitted { module: "erlang", function: "/=", arity: 2, footprint: 0,
        collects: true, suspends: false, may_exit: true, fetch_local: true },
    Admitted { module: "erlang", function: "<", arity: 2, footprint: 0,
        collects: true, suspends: false, may_exit: true, fetch_local: true },
    Admitted { module: "erlang", function: "=<", arity: 2, footprint: 0,
        collects: true, suspends: false, may_exit: true, fetch_local: true },
    Admitted { module: "erlang", function: ">", arity: 2, footprint: 0,
        collects: true, suspends: false, may_exit: true, fetch_local: true },
    Admitted { module: "erlang", function: "is_binary", arity: 1, footprint: 0,
        collects: true, suspends: false, may_exit: true, fetch_local: true },
    Admitted { module: "erlang", function: "is_bitstring", arity: 1, footprint: 0,
        collects: true, suspends: false, may_exit: true, fetch_local: true },
    Admitted { module: "erlang", function: "is_boolean", arity: 1, footprint: 0,
        collects: true, suspends: false, may_exit: true, fetch_local: true },
    Admitted { module: "erlang", function: "is_float", arity: 1, footprint: 0,
        collects: true, suspends: false, may_exit: true, fetch_local: true },
    Admitted { module: "erlang", function: "is_function", arity: 1, footprint: 0,
        collects: true, suspends: false, may_exit: true, fetch_local: true },
    Admitted { module: "erlang", function: "is_integer", arity: 1, footprint: 0,
        collects: true, suspends: false, may_exit: true, fetch_local: true },
    Admitted { module: "erlang", function: "is_list", arity: 1, footprint: 0,
        collects: true, suspends: false, may_exit: true, fetch_local: true },
    Admitted { module: "erlang", function: "is_map", arity: 1, footprint: 0,
        collects: true, suspends: false, may_exit: true, fetch_local: true },
    Admitted { module: "erlang", function: "is_number", arity: 1, footprint: 0,
        collects: true, suspends: false, may_exit: true, fetch_local: true },
    Admitted { module: "erlang", function: "is_pid", arity: 1, footprint: 0,
        collects: true, suspends: false, may_exit: true, fetch_local: true },
    Admitted { module: "erlang", function: "is_port", arity: 1, footprint: 0,
        collects: true, suspends: false, may_exit: true, fetch_local: true },
    Admitted { module: "erlang", function: "is_reference", arity: 1, footprint: 0,
        collects: true, suspends: false, may_exit: true, fetch_local: true },
    Admitted { module: "erlang", function: "is_tuple", arity: 1, footprint: 0,
        collects: true, suspends: false, may_exit: true, fetch_local: true },
    // Pure and bounded guards, arithmetic, binary/tuple/map reads, and term cmp (eighteenth batch; zero `set_trap`):
    Admitted { module: "erlang", function: "is_function", arity: 2, footprint: 0,
        collects: true, suspends: false, may_exit: true, fetch_local: true },
    Admitted { module: "erlang", function: "is_record", arity: 2, footprint: 0,
        collects: true, suspends: false, may_exit: true, fetch_local: true },
    Admitted { module: "erlang", function: "is_record", arity: 3, footprint: 0,
        collects: true, suspends: false, may_exit: true, fetch_local: true },
    Admitted { module: "erlang", function: "is_integer", arity: 3, footprint: 0,
        collects: true, suspends: false, may_exit: true, fetch_local: true },
    Admitted { module: "erlang", function: "+", arity: 1, footprint: 0,
        collects: true, suspends: false, may_exit: true, fetch_local: true },
    Admitted { module: "erlang", function: "/", arity: 2, footprint: 0,
        collects: true, suspends: false, may_exit: true, fetch_local: true },
    Admitted { module: "erlang", function: "binary_part", arity: 3, footprint: 0,
        collects: true, suspends: false, may_exit: true, fetch_local: true },
    Admitted { module: "erlang", function: "insert_element", arity: 3, footprint: 0,
        collects: true, suspends: false, may_exit: true, fetch_local: true },
    Admitted { module: "erlang", function: "delete_element", arity: 2, footprint: 0,
        collects: true, suspends: false, may_exit: true, fetch_local: true },
    Admitted { module: "maps", function: "get", arity: 2, footprint: 0,
        collects: true, suspends: false, may_exit: true, fetch_local: true },
    Admitted { module: "binary", function: "first", arity: 1, footprint: 0,
        collects: true, suspends: false, may_exit: true, fetch_local: true },
    Admitted { module: "binary", function: "last", arity: 1, footprint: 0,
        collects: true, suspends: false, may_exit: true, fetch_local: true },
    Admitted { module: "binary", function: "at", arity: 2, footprint: 0,
        collects: true, suspends: false, may_exit: true, fetch_local: true },
    Admitted { module: "binary", function: "part", arity: 2, footprint: 0,
        collects: true, suspends: false, may_exit: true, fetch_local: true },
    Admitted { module: "binary", function: "part", arity: 3, footprint: 0,
        collects: true, suspends: false, may_exit: true, fetch_local: true },
    Admitted { module: "erts_internal", function: "cmp_term", arity: 2, footprint: 0,
        collects: true, suspends: false, may_exit: true, fetch_local: true },
    // Pure math, binary_part/2, float formatting/parsing, and constant time units (nineteenth batch; zero `set_trap`):
    Admitted { module: "math", function: "sqrt", arity: 1, footprint: 0,
        collects: true, suspends: false, may_exit: true, fetch_local: true },
    Admitted { module: "math", function: "floor", arity: 1, footprint: 0,
        collects: true, suspends: false, may_exit: true, fetch_local: true },
    Admitted { module: "math", function: "ceil", arity: 1, footprint: 0,
        collects: true, suspends: false, may_exit: true, fetch_local: true },
    Admitted { module: "math", function: "log", arity: 1, footprint: 0,
        collects: true, suspends: false, may_exit: true, fetch_local: true },
    Admitted { module: "math", function: "log2", arity: 1, footprint: 0,
        collects: true, suspends: false, may_exit: true, fetch_local: true },
    Admitted { module: "math", function: "log10", arity: 1, footprint: 0,
        collects: true, suspends: false, may_exit: true, fetch_local: true },
    Admitted { module: "math", function: "exp", arity: 1, footprint: 0,
        collects: true, suspends: false, may_exit: true, fetch_local: true },
    Admitted { module: "math", function: "pow", arity: 2, footprint: 0,
        collects: true, suspends: false, may_exit: true, fetch_local: true },
    Admitted { module: "erlang", function: "binary_part", arity: 2, footprint: 0,
        collects: true, suspends: false, may_exit: true, fetch_local: true },
    Admitted { module: "erlang", function: "float_to_binary", arity: 1, footprint: 0,
        collects: true, suspends: false, may_exit: true, fetch_local: true },
    Admitted { module: "erlang", function: "float_to_binary", arity: 2, footprint: 0,
        collects: true, suspends: false, may_exit: true, fetch_local: true },
    Admitted { module: "erlang", function: "float_to_list", arity: 2, footprint: 0,
        collects: true, suspends: false, may_exit: true, fetch_local: true },
    Admitted { module: "erlang", function: "binary_to_float", arity: 1, footprint: 0,
        collects: true, suspends: false, may_exit: true, fetch_local: true },
    Admitted { module: "erlang", function: "list_to_float", arity: 1, footprint: 0,
        collects: true, suspends: false, may_exit: true, fetch_local: true },
    Admitted { module: "erts_internal", function: "time_unit", arity: 0, footprint: 0,
        collects: true, suspends: false, may_exit: true, fetch_local: true },
    Admitted { module: "erts_internal", function: "perf_counter_unit", arity: 0, footprint: 0,
        collects: true, suspends: false, may_exit: true, fetch_local: true },
    // Integer/atom/binary conversions, unsigned codecs, bin_is_7bit, and clock reads (twentieth batch; `integer_to_binary/1,2` yield via `bignum::to_binary`, remaining 14 zero `set_trap`):
    Admitted { module: "erlang", function: "integer_to_binary", arity: 1, footprint: 0,
        collects: true, suspends: true, may_exit: true, fetch_local: true },
    Admitted { module: "erlang", function: "integer_to_binary", arity: 2, footprint: 0,
        collects: true, suspends: true, may_exit: true, fetch_local: true },
    Admitted { module: "erlang", function: "atom_to_binary", arity: 2, footprint: 0,
        collects: true, suspends: false, may_exit: true, fetch_local: true },
    Admitted { module: "binary", function: "encode_unsigned", arity: 1, footprint: 0,
        collects: true, suspends: false, may_exit: true, fetch_local: true },
    Admitted { module: "binary", function: "encode_unsigned", arity: 2, footprint: 0,
        collects: true, suspends: false, may_exit: true, fetch_local: true },
    Admitted { module: "binary", function: "decode_unsigned", arity: 1, footprint: 0,
        collects: true, suspends: false, may_exit: true, fetch_local: true },
    Admitted { module: "binary", function: "decode_unsigned", arity: 2, footprint: 0,
        collects: true, suspends: false, may_exit: true, fetch_local: true },
    Admitted { module: "binary", function: "referenced_byte_size", arity: 1, footprint: 0,
        collects: true, suspends: false, may_exit: true, fetch_local: true },
    Admitted { module: "unicode", function: "bin_is_7bit", arity: 1, footprint: 0,
        collects: true, suspends: false, may_exit: true, fetch_local: true },
    Admitted { module: "erlang", function: "binary_to_atom", arity: 2, footprint: FP_WORLD,
        collects: true, suspends: false, may_exit: true, fetch_local: true },
    Admitted { module: "erlang", function: "binary_to_existing_atom", arity: 2, footprint: FP_WORLD,
        collects: true, suspends: false, may_exit: true, fetch_local: true },
    Admitted { module: "erlang", function: "list_to_existing_atom", arity: 1, footprint: FP_WORLD,
        collects: true, suspends: false, may_exit: true, fetch_local: true },
    Admitted { module: "erlang", function: "system_time", arity: 0, footprint: FP_WORLD,
        collects: true, suspends: false, may_exit: true, fetch_local: true },
    Admitted { module: "erlang", function: "system_time", arity: 1, footprint: FP_WORLD,
        collects: true, suspends: false, may_exit: true, fetch_local: true },
    Admitted { module: "os", function: "system_time", arity: 0, footprint: FP_WORLD,
        collects: true, suspends: false, may_exit: true, fetch_local: true },
    Admitted { module: "erlang", function: "timestamp", arity: 0, footprint: FP_WORLD,
        collects: true, suspends: false, may_exit: true, fetch_local: true },
    // Time/perf_counter reads (zero `set_trap`) and pure yielding iolist/binary/map/checksum/tuple BIFs (twenty-first batch):
    Admitted { module: "erlang", function: "time_offset", arity: 0, footprint: FP_WORLD,
        collects: true, suspends: false, may_exit: true, fetch_local: true },
    Admitted { module: "erlang", function: "time_offset", arity: 1, footprint: FP_WORLD,
        collects: true, suspends: false, may_exit: true, fetch_local: true },
    Admitted { module: "os", function: "timestamp", arity: 0, footprint: FP_WORLD,
        collects: true, suspends: false, may_exit: true, fetch_local: true },
    Admitted { module: "os", function: "perf_counter", arity: 0, footprint: FP_WORLD,
        collects: true, suspends: false, may_exit: true, fetch_local: true },
    Admitted { module: "erlang", function: "iolist_size", arity: 1, footprint: 0,
        collects: true, suspends: true, may_exit: true, fetch_local: true },
    Admitted { module: "erlang", function: "iolist_to_iovec", arity: 1, footprint: 0,
        collects: true, suspends: true, may_exit: true, fetch_local: true },
    Admitted { module: "binary", function: "list_to_bin", arity: 1, footprint: 0,
        collects: true, suspends: true, may_exit: true, fetch_local: true },
    Admitted { module: "erlang", function: "binary_to_list", arity: 3, footprint: 0,
        collects: true, suspends: true, may_exit: true, fetch_local: true },
    Admitted { module: "erlang", function: "bitstring_to_list", arity: 1, footprint: 0,
        collects: true, suspends: true, may_exit: true, fetch_local: true },
    Admitted { module: "maps", function: "values", arity: 1, footprint: 0,
        collects: true, suspends: true, may_exit: true, fetch_local: true },
    Admitted { module: "erlang", function: "md5", arity: 1, footprint: 0,
        collects: true, suspends: true, may_exit: true, fetch_local: true },
    Admitted { module: "erlang", function: "crc32", arity: 1, footprint: 0,
        collects: true, suspends: true, may_exit: true, fetch_local: true },
    Admitted { module: "erlang", function: "crc32", arity: 2, footprint: 0,
        collects: true, suspends: true, may_exit: true, fetch_local: true },
    Admitted { module: "erlang", function: "adler32", arity: 1, footprint: 0,
        collects: true, suspends: true, may_exit: true, fetch_local: true },
    Admitted { module: "erlang", function: "adler32", arity: 2, footprint: 0,
        collects: true, suspends: true, may_exit: true, fetch_local: true },
    Admitted { module: "erlang", function: "tuple_to_list", arity: 1, footprint: 0,
        collects: true, suspends: true, may_exit: true, fetch_local: true },
    // Pure/world non-yielding and pure yielding map/tuple/binary/hash/etf BIFs (twenty-second batch):
    Admitted { module: "erlang", function: "unique_integer", arity: 0, footprint: FP_WORLD,
        collects: true, suspends: false, may_exit: true, fetch_local: true },
    Admitted { module: "erlang", function: "get", arity: 0, footprint: FP_WORLD,
        collects: true, suspends: false, may_exit: true, fetch_local: true },
    Admitted { module: "ets", function: "is_compiled_ms", arity: 1, footprint: 0,
        collects: true, suspends: false, may_exit: true, fetch_local: true },
    Admitted { module: "maps", function: "from_keys", arity: 2, footprint: 0,
        collects: true, suspends: true, may_exit: true, fetch_local: true },
    Admitted { module: "erlang", function: "make_tuple", arity: 2, footprint: 0,
        collects: true, suspends: true, may_exit: true, fetch_local: true },
    Admitted { module: "erlang", function: "make_tuple", arity: 3, footprint: 0,
        collects: true, suspends: true, may_exit: true, fetch_local: true },
    Admitted { module: "binary", function: "copy", arity: 1, footprint: 0,
        collects: true, suspends: true, may_exit: true, fetch_local: true },
    Admitted { module: "binary", function: "copy", arity: 2, footprint: 0,
        collects: true, suspends: true, may_exit: true, fetch_local: true },
    Admitted { module: "erlang", function: "phash2", arity: 1, footprint: 0,
        collects: true, suspends: true, may_exit: true, fetch_local: true },
    Admitted { module: "erlang", function: "phash2", arity: 2, footprint: 0,
        collects: true, suspends: true, may_exit: true, fetch_local: true },
    Admitted { module: "erlang", function: "phash", arity: 2, footprint: 0,
        collects: true, suspends: true, may_exit: true, fetch_local: true },
    Admitted { module: "erlang", function: "external_size", arity: 1, footprint: 0,
        collects: true, suspends: true, may_exit: true, fetch_local: true },
    Admitted { module: "erlang", function: "external_size", arity: 2, footprint: 0,
        collects: true, suspends: true, may_exit: true, fetch_local: true },
    // World non-yielding ETS/atomics/counters BIFs (twenty-third batch):
    Admitted { module: "ets", function: "info", arity: 1, footprint: FP_WORLD,
        collects: true, suspends: false, may_exit: true, fetch_local: true },
    Admitted { module: "ets", function: "last", arity: 1, footprint: FP_WORLD,
        collects: true, suspends: false, may_exit: true, fetch_local: true },
    Admitted { module: "ets", function: "prev", arity: 2, footprint: FP_WORLD,
        collects: true, suspends: false, may_exit: true, fetch_local: true },
    Admitted { module: "ets", function: "first_lookup", arity: 1, footprint: FP_WORLD,
        collects: true, suspends: false, may_exit: true, fetch_local: true },
    Admitted { module: "ets", function: "last_lookup", arity: 1, footprint: FP_WORLD,
        collects: true, suspends: false, may_exit: true, fetch_local: true },
    Admitted { module: "ets", function: "next_lookup", arity: 2, footprint: FP_WORLD,
        collects: true, suspends: false, may_exit: true, fetch_local: true },
    Admitted { module: "ets", function: "prev_lookup", arity: 2, footprint: FP_WORLD,
        collects: true, suspends: false, may_exit: true, fetch_local: true },
    Admitted { module: "ets", function: "rename", arity: 2, footprint: FP_WORLD,
        collects: true, suspends: false, may_exit: true, fetch_local: true },
    Admitted { module: "ets", function: "setopts", arity: 2, footprint: FP_WORLD,
        collects: true, suspends: false, may_exit: true, fetch_local: true },
    Admitted { module: "atomics", function: "get", arity: 2, footprint: FP_WORLD,
        collects: true, suspends: false, may_exit: true, fetch_local: true },
    Admitted { module: "atomics", function: "put", arity: 3, footprint: FP_WORLD,
        collects: true, suspends: false, may_exit: true, fetch_local: true },
    Admitted { module: "atomics", function: "add", arity: 3, footprint: FP_WORLD,
        collects: true, suspends: false, may_exit: true, fetch_local: true },
    Admitted { module: "atomics", function: "add_get", arity: 3, footprint: FP_WORLD,
        collects: true, suspends: false, may_exit: true, fetch_local: true },
    Admitted { module: "atomics", function: "exchange", arity: 3, footprint: FP_WORLD,
        collects: true, suspends: false, may_exit: true, fetch_local: true },
    Admitted { module: "erts_internal", function: "counters_get", arity: 2, footprint: FP_WORLD,
        collects: true, suspends: false, may_exit: true, fetch_local: true },
    Admitted { module: "erts_internal", function: "counters_put", arity: 3, footprint: FP_WORLD,
        collects: true, suspends: false, may_exit: true, fetch_local: true },
    // World/pure ETS/atomics/counters/erlang/map_next BIFs (twenty-fourth batch):
    Admitted { module: "ets", function: "insert_new", arity: 2, footprint: FP_WORLD,
        collects: true, suspends: false, may_exit: true, fetch_local: true },
    Admitted { module: "ets", function: "update_counter", arity: 3, footprint: FP_WORLD,
        collects: true, suspends: false, may_exit: true, fetch_local: true },
    Admitted { module: "ets", function: "update_element", arity: 3, footprint: FP_WORLD,
        collects: true, suspends: false, may_exit: true, fetch_local: true },
    Admitted { module: "ets", function: "slot", arity: 2, footprint: FP_WORLD,
        collects: true, suspends: false, may_exit: true, fetch_local: true },
    Admitted { module: "ets", function: "match_spec_compile", arity: 1, footprint: FP_WORLD,
        collects: true, suspends: false, may_exit: true, fetch_local: true },
    Admitted { module: "erts_internal", function: "counters_add", arity: 3, footprint: FP_WORLD,
        collects: true, suspends: false, may_exit: true, fetch_local: true },
    Admitted { module: "erts_internal", function: "map_next", arity: 3, footprint: 0,
        collects: true, suspends: false, may_exit: true, fetch_local: true },
    Admitted { module: "erlang", function: "unique_integer", arity: 1, footprint: FP_WORLD,
        collects: true, suspends: false, may_exit: true, fetch_local: true },
    // Pure non-yielding/yielding tuple/packet/binary-search BIFs (twenty-fifth batch):
    Admitted { module: "erlang", function: "append_element", arity: 2, footprint: 0,
        collects: true, suspends: false, may_exit: true, fetch_local: true },
    Admitted { module: "erlang", function: "decode_packet", arity: 3, footprint: 0,
        collects: true, suspends: false, may_exit: true, fetch_local: true },
    Admitted { module: "binary", function: "split", arity: 2, footprint: 0,
        collects: true, suspends: true, may_exit: true, fetch_local: true },
    Admitted { module: "binary", function: "split", arity: 3, footprint: 0,
        collects: true, suspends: true, may_exit: true, fetch_local: true },
    Admitted { module: "binary", function: "match", arity: 2, footprint: 0,
        collects: true, suspends: true, may_exit: true, fetch_local: true },
    Admitted { module: "binary", function: "match", arity: 3, footprint: 0,
        collects: true, suspends: true, may_exit: true, fetch_local: true },
    Admitted { module: "binary", function: "matches", arity: 2, footprint: 0,
        collects: true, suspends: true, may_exit: true, fetch_local: true },
    Admitted { module: "binary", function: "matches", arity: 3, footprint: 0,
        collects: true, suspends: true, may_exit: true, fetch_local: true },
    // Pattern-compile / match-spec-run / term-encoding BIFs (twenty-sixth batch):
    Admitted { module: "binary", function: "compile_pattern", arity: 1, footprint: FP_WORLD,
        collects: true, suspends: false, may_exit: true, fetch_local: true },
    Admitted { module: "ets", function: "match_spec_run_r", arity: 3, footprint: 0,
        collects: true, suspends: true, may_exit: true, fetch_local: true },
    Admitted { module: "erlang", function: "term_to_binary", arity: 1, footprint: 0,
        collects: true, suspends: true, may_exit: true, fetch_local: true },
    Admitted { module: "erlang", function: "term_to_binary", arity: 2, footprint: 0,
        collects: true, suspends: true, may_exit: true, fetch_local: true },
    Admitted { module: "erlang", function: "term_to_iovec", arity: 1, footprint: 0,
        collects: true, suspends: true, may_exit: true, fetch_local: true },
    Admitted { module: "erlang", function: "term_to_iovec", arity: 2, footprint: 0,
        collects: true, suspends: true, may_exit: true, fetch_local: true },
    // Pure / read-only non-suspending F0Commutes BIF batch (twenty-seventh batch, V1b;
    // display_string/2 writes stdout/stderr):
    Admitted { module: "erlang", function: "system_info", arity: 1, footprint: FP_WORLD,
        collects: true, suspends: false, may_exit: true, fetch_local: true },
    Admitted { module: "os", function: "getenv", arity: 1, footprint: FP_WORLD,
        collects: true, suspends: false, may_exit: true, fetch_local: true },
    Admitted { module: "erlang", function: "module_loaded", arity: 1, footprint: FP_WORLD,
        collects: true, suspends: false, may_exit: true, fetch_local: true },
    Admitted { module: "file", function: "native_name_encoding", arity: 0, footprint: 0,
        collects: true, suspends: false, may_exit: true, fetch_local: true },
    Admitted { module: "erlang", function: "registered", arity: 0, footprint: FP_WORLD,
        collects: true, suspends: false, may_exit: true, fetch_local: true },
    Admitted { module: "erlang", function: "processes", arity: 0, footprint: FP_WORLD,
        collects: true, suspends: false, may_exit: true, fetch_local: true },
    Admitted { module: "erlang", function: "ports", arity: 0, footprint: FP_WORLD,
        collects: true, suspends: false, may_exit: true, fetch_local: true },
    Admitted { module: "erlang", function: "has_prepared_code_on_load", arity: 1, footprint: FP_WORLD,
        collects: true, suspends: false, may_exit: true, fetch_local: true },
    Admitted { module: "erlang", function: "display_string", arity: 2, footprint: FP_WORLD,
        collects: true, suspends: false, may_exit: true, fetch_local: true },
    // Pure and read-only non-suspending F0Commutes OTP 29 BIF batch (twenty-eighth batch):
    Admitted { module: "erlang", function: "list_to_tuple", arity: 1, footprint: 0,
        collects: true, suspends: false, may_exit: true, fetch_local: true },
    Admitted { module: "unicode", function: "characters_to_list", arity: 2, footprint: 0,
        collects: true, suspends: false, may_exit: true, fetch_local: true },
    Admitted { module: "erlang", function: "function_exported", arity: 3, footprint: FP_WORLD,
        collects: true, suspends: false, may_exit: true, fetch_local: true },
    Admitted { module: "unicode", function: "characters_to_binary", arity: 2, footprint: 0,
        collects: true, suspends: false, may_exit: true, fetch_local: true },
    Admitted { module: "erlang", function: "pid_to_list", arity: 1, footprint: 0,
        collects: true, suspends: false, may_exit: true, fetch_local: true },
    Admitted { module: "erlang", function: "port_to_list", arity: 1, footprint: 0,
        collects: true, suspends: false, may_exit: true, fetch_local: true },
    Admitted { module: "erlang", function: "is_builtin", arity: 3, footprint: 0,
        collects: true, suspends: false, may_exit: true, fetch_local: true },
    Admitted { module: "erlang", function: "md5_update", arity: 2, footprint: 0,
        collects: true, suspends: false, may_exit: true, fetch_local: true },
    Admitted { module: "erlang", function: "nodes", arity: 1, footprint: FP_WORLD,
        collects: true, suspends: false, may_exit: true, fetch_local: true },
    Admitted { module: "erts_internal", function: "list_to_integer", arity: 2, footprint: 0,
        collects: true, suspends: false, may_exit: true, fetch_local: true },
    Admitted { module: "erlang", function: "loaded", arity: 0, footprint: FP_WORLD,
        collects: true, suspends: false, may_exit: true, fetch_local: true },
    Admitted { module: "erlang", function: "md5_final", arity: 1, footprint: 0,
        collects: true, suspends: false, may_exit: true, fetch_local: true },
    Admitted { module: "erlang", function: "md5_init", arity: 0, footprint: 0,
        collects: true, suspends: false, may_exit: true, fetch_local: true },
    Admitted { module: "erlang", function: "nodes", arity: 2, footprint: FP_WORLD,
        collects: true, suspends: false, may_exit: true, fetch_local: true },
    Admitted { module: "erlang", function: "pre_loaded", arity: 0, footprint: FP_WORLD,
        collects: true, suspends: false, may_exit: true, fetch_local: true },
    Admitted { module: "erlang", function: "ref_to_list", arity: 1, footprint: FP_WORLD,
        collects: true, suspends: false, may_exit: true, fetch_local: true },
    Admitted { module: "os", function: "getpid", arity: 0, footprint: FP_WORLD,
        collects: true, suspends: false, may_exit: true, fetch_local: true },
    Admitted { module: "net_kernel", function: "dflag_unicode_io", arity: 1, footprint: 0,
        collects: true, suspends: false, may_exit: true, fetch_local: true },
    Admitted { module: "io", function: "printable_range", arity: 0, footprint: 0,
        collects: true, suspends: false, may_exit: true, fetch_local: true },
    Admitted { module: "error_logger", function: "warning_map", arity: 0, footprint: 0,
        collects: true, suspends: false, may_exit: true, fetch_local: true },
    Admitted { module: "string", function: "list_to_float", arity: 1, footprint: 0,
        collects: true, suspends: false, may_exit: true, fetch_local: true },
    // Pure yielding regex BIFs (twenty-ninth batch):
    Admitted { module: "re", function: "run", arity: 3, footprint: 0,
        collects: true, suspends: true, may_exit: true, fetch_local: true },
    Admitted { module: "re", function: "run", arity: 2, footprint: 0,
        collects: true, suspends: true, may_exit: true, fetch_local: true },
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

/// Number of `Runtime.Sync`-admitted (`fetch_local: false`) builtins.
pub const SYNC_ADMITTED_COUNT: usize = 7;

/// **The `Runtime.Sync`-admitted builtins** (`fetch_local: false`): non-suspending BIFs that break
/// `fetch_commutes` (`Spec/FetchApart.lean`'s `fetchCommuteBreakers`) and run after an explicit
/// source-side prefix catch-up (`Runtime.Sync` / `drainPrefix` / `effectAhead_sync`), keeping
/// `ADMITTED` / `f0Builtins` strictly `fetch_local: true`. Row for row equal to
/// `proofs/BeamcProofs/Spec/F0Builtins.lean`'s `f0SyncBuiltins` (`sync_builtins_match_the_lean_spec`).
///
/// Excluded on purpose from this batch:
/// - `erlang:demonitor/2` (`[flush]` removes matching `DOWN` messages directly from `p.mbox`).
/// - `erlang:exit/2` (legacy self-exit with `kill` or `!trap_exit` calls `die_now` inline).
/// - `erlang:is_process_alive/1` (calls `process_request::wait_for`, so `suspends: true`).
/// - `erlang:process_flag/2` (`save_calls` / `max_heap_size` remain outside the blanket gate).
pub const SYNC_ADMITTED: [Admitted; SYNC_ADMITTED_COUNT] = [
    Admitted { module: "erlang", function: "group_leader", arity: 0, footprint: FP_WORLD,
        collects: true, suspends: false, may_exit: true, fetch_local: false },
    Admitted { module: "erlang", function: "unlink", arity: 1, footprint: FP_WORLD,
        collects: true, suspends: false, may_exit: true, fetch_local: false },
    Admitted { module: "erlang", function: "monitor", arity: 2, footprint: FP_WORLD,
        collects: true, suspends: false, may_exit: true, fetch_local: false },
    Admitted { module: "erlang", function: "link", arity: 1, footprint: FP_WORLD,
        collects: true, suspends: false, may_exit: true, fetch_local: false },
    Admitted { module: "erlang", function: "send", arity: 3, footprint: FP_WORLD,
        collects: true, suspends: false, may_exit: true, fetch_local: false },
    Admitted { module: "erlang", function: "send", arity: 2, footprint: FP_WORLD,
        collects: true, suspends: false, may_exit: true, fetch_local: false },
    Admitted { module: "erlang", function: "monitor", arity: 3, footprint: FP_WORLD,
        collects: true, suspends: false, may_exit: true, fetch_local: false },
];

/// Does row `index` of `SYNC_ADMITTED` name `module:function/arity`?
fn sync_admitted_at(index: usize, module: &str, function: &str, arity: usize) -> bool {
    admitted_row(SYNC_ADMITTED[index], module, function, arity)
}

/// `module:function/arity` is a `Runtime.Sync`-admitted (`fetch_local: false`) builtin.
pub fn sync_builtin(module: &str, function: &str, arity: usize) -> bool {
    let mut i = 0;
    loop {
        if i >= SYNC_ADMITTED_COUNT {
            break false;
        }
        if sync_admitted_at(i, module, function, arity) {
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
pub const ARG_ADMITTED_COUNT: usize = 8;

/// **The argument-admitted builtins**, the one list (beamrt's gate reads it, `certified.rs`
/// `admitted_call`): exactly the argument shapes `hello`'s OTP boot (hello88, production build,
/// OTP 29.1.2 modules) calls them with, measured by an argument log of every call (family 10 of
/// the b3 gate log, main `85089a81`); calls per row in the PR. A shape the boot does not use is
/// not admitted.
/// * `erlang:finish_loading([])` (no module to finish: `ok`);
/// * `erlang:process_flag/2`: `trap_exit` `true`, `priority` `max` / `high`,
///   `message_queue_data` `off_heap`, `async_dist` `true`, `monitor_nodes` and
///   `{monitor_nodes, Opts}` `true`.
///
/// Not admitted (lead ruling 12-17 14:27): `os:set_signal(sigcont | sigwinch, handle)`, called
/// by `prim_tty_sighandler:init/1` inside `erl_signal_server`, which then receives the forwarded
/// OS signals: an arrival the caller caused, outside F0; it waits for F2's arrival model with the
/// port family (`PORT-FAMILY-F2`).
///
/// Not admitted (lead ruling 12-21 20:01, `SYSTEM-LOGGER-F2`): `erlang:system_flag(system_logger, Pid)`,
/// called by `logger_proxy` with its own pid: the runtime then sends its error reports
/// (`system_logger.rs` `report_error`: `process_error`, `max_heap_reached`, `too_many_processes`,
/// none of them gated) to the caller, an arrival the caller caused, outside F0; it waits for
/// Front C's arrival model.
///
/// A row enters only with its Lean row semantics. The boot's other family-10 shapes enter with
/// their owners' rows (lead ruling 12-16 12:08): `process_info` of another process
/// (`ARG-ROW-PINFO-OTHER`, F2), the caller's own `registered_name` / `current_stacktrace`
/// (`ARG-ROW-PINFO-SELF`, `SelfPid` rows), `erts_internal:scheduler_wall_time(false)`
/// (`ARG-ROW-SWT-SUSPEND`); the three are rows of `proofs/scoreboard/SCOPE_REJECT.jsonl`. `SelfPid`
/// has no row today: it is for `ARG-ROW-PINFO-SELF`.
pub const ARG_ADMITTED: [ArgAdmitted; ARG_ADMITTED_COUNT] = [
    ArgAdmitted { module: "erlang", function: "finish_loading", arity: 1, pats: [ArgPat::Nil, ArgPat::Any] },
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

/// The runtime-entry table (`rt-row-family` v2.1, R2): one row per runtime entry the machine
/// model gives a row, keyed by `NativeThunk`. `MachEv.entryOf` (`proofs/BeamcProofs/Sim/MachEv.lean`)
/// is its mirror, checked by a test that parses the Lean text (`rt_entries_match_the_lean_table`;
/// R2b replaces it by a kernel lemma over the extracted table), and
/// the certified build's runtime callees (`encode::verify::certified_rt_symbol`) are read off the
/// `admitted` column.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum RtKind {
    /// A BIF through `CallBifDirect`: the oracle's `bifStep`, the result in `retReg` or an exception.
    OracleValue,
    /// A BIF or an export through `ApplyMfaPacked`: `bifStep` with the result in `x0` and `xret`
    /// returned, or `0` with an exception; else the export's x-entry.
    OracleXRet,
    /// The Lean specification's value (`Prim.eval`, `FullPrim` arithmetic).
    SpecValue,
    /// The Lean specification's boolean (branch-only `Prim`).
    SpecBool,
    /// The term order's sign (`BifCmp`).
    SpecSign,
    /// `ApplyMfa` / `ApplyFun` / `MakeFun`: APPLY-CALLEE-AGREE's clause.
    Resolver,
    RtYield,
    RtRaise,
    RtGcAlloc,
    RtGrow,
    /// The receive thunks (`recv_peek` / `recv_next` / `recv_remove` / `recv_wait`): the
    /// mailbox rows of Front C (#1704, `RowSem.recvPeek` …); `recv_wait` suspends.
    RtRecv,
    /// `CallRt Send` (Front C #1704).
    RtSend,
    /// The shared primitive thunk (`beamrt_prim_thunk`): what one call does is the row of the
    /// primitive it runs (`ADMITTED_PRIMS`, by the `PrimOp` its descriptor names).
    PrimDispatch,
    /// Inline binary-match thunks (`beamrt_bs_start_match_thunk` / `beamrt_bs_match_thunk`,
    /// `exports.rs:2285,2299`): operate on a frame `BsMatchState` slot.
    RtBs,
}

impl RtKind {
    /// The `Spec*` kinds.
    pub fn is_spec(self) -> bool {
        matches!(self, RtKind::SpecValue | RtKind::SpecBool | RtKind::SpecSign)
    }
}

/// Source-level footprint bits (a mask over three independent parts, v2.1 P2-1).
pub const FP_WORLD: u8 = 1;
pub const FP_PROC_LOCAL: u8 = 2;
pub const FP_MAILBOX: u8 = 4;
/// The footprint the certified build admits today (v2.1 P1-1: Oracle rows do not constrain the
/// world the oracle returns).
pub const CERTIFIED_FOOTPRINT: u8 = FP_WORLD;

/// `ProcessCtx` fields an entry may write besides OSBODY's common ones (`MachEv.CtxField`).
pub const CTX_SAVED_SP: u16 = 1 << 1;
pub const CTX_HEAP_LIMIT: u16 = 1 << 3;
pub const CTX_STACK_LIMIT: u16 = 1 << 4;
pub const CTX_EXC_CLASS: u16 = 1 << 6;
pub const CTX_EXC_REASON: u16 = 1 << 7;
pub const CTX_EXC_TRACE: u16 = 1 << 8;
/// The exception fields.
pub const CTX_EXC: u16 = CTX_EXC_CLASS | CTX_EXC_REASON | CTX_EXC_TRACE;

/// What a call of the entry leaves in `cret`, for the segment producer (`segprod`): the column
/// that makes a row a producer pattern (`CallRt sym ⇒ Barrier{row}`).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum RtResult {
    /// The producer has its own rule for the entry (T5 / T6 / T8 / T9 / T13); the calling-
    /// convention columns below are not read.
    Own,
    /// A code address: the following `CallInd` (to it) is the call, and the barrier. The first
    /// `args - 1` machine arguments are the barrier's leading operands, the last one the
    /// immediate count of x-register operands that follow them.
    Resolver,
    /// A fresh term (the barrier's result). Machine arguments: the callee's x-entry, an
    /// immediate, the immediate count of x-register operands (`MakeFun`).
    Fresh,
    /// The shared primitive thunk: the row is the primitive's (`prim_row`), found by the
    /// `PrimOp` of the descriptor the first machine argument names (`MachOp::PrimDesc`,
    /// `PhysMachFunction::prims`). Machine arguments: the descriptor, the immediate count of
    /// x-register operands. As `call_suspends` for a builtin through a dispatch thunk, the
    /// thunk row carries only its own columns.
    PrimDispatch,
    /// Term arithmetic (`BifAdd`, `BifSub`): a term, or the failure sentinel. Machine arguments: the
    /// two operands.
    Arith,
}

/// What a call of an admitted primitive (`ADMITTED_PRIMS`) leaves in `cret`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum PrimResult {
    /// The value the row gives (a query): it reads the world, does not change it and emits no
    /// event (Lean: the primitive's `RowSem` query arm, `tr = []`, `w₁ = world`). The result is
    /// `cret` alone (no x-register results); the barrier's result.
    Query,
    /// `n` terms in `ctx.x_regs[0..n]` with `cret` = 1, or `cret` = 0 with an exception pending. The
    /// barrier's results are those `n` words; `cret` is only checked (`prim_fail_sentinel`).
    XRegs(u32),
    /// `nargs - 1` terms in `ctx.x_regs[0..nargs - 1]` with `cret` = 1, or `cret` = 0 on failure
    /// (`MapGetElements`: the failure is a branch when `PRIM_BRANCH_ONLY` is set in `nargs`).
    XRegsTail,
}

/// The source barriers a producer row stands for (`certcheck_mach::path_check::B_*`).
pub const BAR_CALL_APPLY: u32 = 3;
pub const BAR_CALL_FUN: u32 = 5;
pub const BAR_MAKE_FUN: u32 = 6;
pub const BAR_PRIM: u32 = 7;
pub const BAR_ADD: u32 = 9;
pub const BAR_SUB: u32 = 10;
pub const BAR_MUL: u32 = 12;

/// One runtime entry.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) struct RtEntry {
    pub(crate) key: NativeThunk,
    pub(crate) kind: RtKind,
    /// Source-level footprint mask (`FP_*`).
    pub(crate) footprint: u8,
    /// The entry may collect.
    pub(crate) collects: bool,
    /// `CTX_*` mask of the fields the entry writes besides OSBODY's common ones.
    pub(crate) ctx_writes: u16,
    /// The entry itself may switch the process out (a yield). A dispatch thunk does not; what a
    /// call through it does also depends on the builtin's row (`call_suspends`).
    pub(crate) suspends: bool,
    /// A pending exit may leave through `exit_helper` on return.
    pub(crate) may_exit: bool,
    /// The certified build may call it (`encode::verify::certified_rt_symbol`). `GcAlloc`, `MakeFun`, `ApplyFun`, `Prim`, `ApplyMfa`, `BifCmp`, `BifAdd`,
    /// `BifSub` and `Send` are called on the cut route only (the strict certificate has no row for them).
    /// `CallBifDirect` is admitted with `cert::tail_bif_direct_row`
    /// and its Lean row lemma (`Sim/F0/TailBifDirect.lean`); `GrowStack` since `STACK-EXIT` closed.
    pub(crate) admitted: bool,
    /// `fetchLocal` (as `Admitted::fetch_local`); only builtin rows must say true, so `Yield` says false.
    pub(crate) fetch_local: bool,
    // Calling-convention columns (the segment producer's; not mirrored in Lean until a
    // statement reads them).
    /// Machine arguments after `ctx`.
    pub(crate) args: u8,
    /// Results in `cret`.
    pub(crate) results: u8,
    /// What the result is (`RtResult`).
    pub(crate) result: RtResult,
    /// The entry may write the process heap.
    pub(crate) writes_heap: bool,
    /// The `cret` value that signals a pending exception (the T11 check after the call).
    pub(crate) fail_sentinel: Option<u64>,
    /// The source barrier (`BAR_*`) the producer pairs the call with; 0: none.
    pub(crate) barrier: u32,
}

/// What one call through thunk row `t` to builtin row `b` may collect: either may.
#[allow(dead_code)] // read by the CallRt ⇒ Barrier producer (V1b, stacked on this table)
pub(crate) fn call_collects(t: RtEntry, b: Admitted) -> bool {
    t.collects || b.collects
}

/// Whether one call through thunk row `t` to builtin row `b` may switch the process out: the
/// thunk itself, or the builtin (P1, 12-15 07:55: the thunk row carries only its own value).
#[allow(dead_code)] // read by the CallRt ⇒ Barrier producer (V1b, stacked on this table)
pub(crate) fn call_suspends(t: RtEntry, b: Admitted) -> bool {
    t.suspends || b.suspends
}

/// Row `i` of `RT_ENTRIES` (a helper, so `rt_row`'s loop reads the constant table by value).
fn rt_entry_at(i: usize) -> RtEntry {
    RT_ENTRIES[i]
}

/// The row of runtime entry `k`, if the table has one: a scan of `RT_ENTRIES` (the shape of
/// `f0_builtin`'s scan; a conditional assignment into an `Option` inside the loop does not
/// translate, Aeneas "Could not match the contexts").
pub(crate) fn rt_row(k: NativeThunk) -> Option<RtEntry> {
    let mut i = 0;
    loop {
        if i >= RT_ENTRIES.len() {
            break None;
        }
        let e = rt_entry_at(i);
        if e.key == k {
            break Some(e);
        }
        i += 1;
    }
}

/// **The table** (R-RT-Yield, R-RT-GcAlloc, R-RT-Raise, R-RT-CallBifDirect,
/// R-RT-XENTRY / ApplyMfaPacked, R-GROW, R-RT-MakeFun, R-RT-ApplyFun, R-RT-MAILBOX,
/// R-RT-ApplyMfa, R-RT-BifCmp).
/// Every other thunk has no row (`unmodeledRow`). A row with no `MachEv` row yet (the receive
/// rows until Front C's #1704 moves onto this table) is not admitted.
pub(crate) const RT_ENTRIES: [RtEntry; 21] = [
    RtEntry { key: NativeThunk::Yield, kind: RtKind::RtYield, footprint: 0, collects: true,
        ctx_writes: 0, suspends: true, may_exit: true, admitted: true, fetch_local: false,
        args: 0, results: 0, result: RtResult::Own, writes_heap: false, fail_sentinel: None, barrier: 0 },
    RtEntry { key: NativeThunk::GcAlloc, kind: RtKind::RtGcAlloc, footprint: 0, collects: true,
        ctx_writes: 0, suspends: false, may_exit: true, admitted: true, fetch_local: true,
        args: 0, results: 0, result: RtResult::Own, writes_heap: false, fail_sentinel: None, barrier: 0 },
    RtEntry { key: NativeThunk::Raise, kind: RtKind::RtRaise, footprint: 0, collects: false,
        ctx_writes: CTX_EXC, suspends: false, may_exit: false, admitted: true, fetch_local: true,
        args: 0, results: 0, result: RtResult::Own, writes_heap: false, fail_sentinel: None, barrier: 0 },
    // The dispatching thunks' `suspends` / `collects` are the thunk's own: a call's value is
    // `call_suspends` / `call_collects` with the builtin row it reaches (a builtin with no row
    // counts as suspending; a trapping BIF such as a long `term_to_binary` does suspend, SF's
    // sfenv4/5).
    RtEntry { key: NativeThunk::CallBifDirect, kind: RtKind::OracleValue, footprint: FP_WORLD,
        collects: true, ctx_writes: CTX_EXC, suspends: false, may_exit: true, admitted: true, fetch_local: true,
        args: 0, results: 0, result: RtResult::Own, writes_heap: false, fail_sentinel: None, barrier: 0 },
    RtEntry { key: NativeThunk::ApplyMfaPacked, kind: RtKind::OracleXRet, footprint: FP_WORLD,
        collects: true, ctx_writes: CTX_EXC, suspends: false, may_exit: true, admitted: true, fetch_local: true,
        args: 0, results: 0, result: RtResult::Own, writes_heap: false, fail_sentinel: None, barrier: 0 },
    // `grow_stack_impl` reads no pending exit: it lowers the stack limit and returns, or ends the
    // process through `stack_exhausted` (`system_limit`), which is `STACK-EXIT`, not `may_exit`.
    RtEntry { key: NativeThunk::GrowStack, kind: RtKind::RtGrow, footprint: 0, collects: false,
        ctx_writes: CTX_STACK_LIMIT | CTX_SAVED_SP, suspends: false, may_exit: false,
        admitted: true, fetch_local: true,
        args: 0, results: 0, result: RtResult::Own, writes_heap: false, fail_sentinel: None, barrier: 0 },
    // R-RT-MakeFun / R-RT-ApplyFun (Front B, #1631): resolvers; neither reads the inbound queue.
    // `MakeFun` and `ApplyFun` are called on the cut route only (`ApplyFun` proved in #2499; `APPLY-VIA-CALLFUN-MACH` closed by `ApplyUnwrapRow` / `ApplyFunRow`).
    // HARD GATE (lead and Fable, 12-17): while `MakeFun` is admitted,
    // `closure_rows::check_linked_keys_unique` must stay in `compile_program_with` (Lean:
    // `Top/ClosureKeyUnique.lean`, CLOSURE-KEY-UNIQUE, #2154). A certified build's local
    // fun rows are exactly its MakeFun targets (`check_local_funs`), so a certified image carries
    // rows, and that check is the only gate between the runtime's
    // row of a closure (by x-entry) and the row `programFuns` takes (by module and FunT index).
    // The gate for the funs the runtime builds is beamrt's `certified::gate_local_fun` (#2409);
    // what may build one: `make_fun_alone_makes_a_local_fun`.
    RtEntry { key: NativeThunk::MakeFun, kind: RtKind::Resolver, footprint: 0, collects: true,
        ctx_writes: 0, suspends: false, may_exit: true, admitted: true, fetch_local: true,
        args: 3, results: 1, result: RtResult::Fresh, writes_heap: true, fail_sentinel: None, barrier: BAR_MAKE_FUN },
    // An export fun runs what `ApplyMfa` does, builtins included: `FP_WORLD`.
    RtEntry { key: NativeThunk::ApplyFun, kind: RtKind::Resolver, footprint: FP_WORLD, collects: true,
        ctx_writes: CTX_EXC, suspends: false, may_exit: true, admitted: true, fetch_local: true,
        args: 2, results: 1, result: RtResult::Resolver, writes_heap: true, fail_sentinel: Some(0), barrier: BAR_CALL_FUN },
    // The shared primitive thunk (`beamrt_prim` -> `prim_impl`, `beamrt/src/prim.rs:1676-1718`;
    // R-RT-ROW-DATA, `ADMITTED_PRIMS`): a dispatch row. Its columns are the dispatcher's
    // own (`prim_impl`, `beamrt/src/prim.rs`), not a call's: what a call does is the row of the
    // primitive its descriptor names (`ADMITTED_PRIMS`; `call_exc_value` reads that row's
    // sentinel, `prim_fail_sentinel`, so the thunk row has none). Calling convention
    // `ctx, desc, n` (`args: 2` the count's position), result `cret`.
    // Its `MachEv` row (`RowSem.prim`, R-RT-GetException / R-RT-ReRaise) tells the primitives apart by the
    // descriptor and is the bound over them: `collects` is `GetException`'s, `ReRaise` never does.
    // Admitted, so `certified_rt_symbol` lets every call of the thunk through: it sees the symbol, not the
    // primitive. What keeps another primitive out is the producer (`prim_row`, on the descriptor) and, in
    // the statement, `RowSem.pre`.
    RtEntry { key: NativeThunk::Prim, kind: RtKind::PrimDispatch, footprint: FP_WORLD, collects: true,
        ctx_writes: CTX_EXC, suspends: false, may_exit: true, admitted: true, fetch_local: true,
        args: 2, results: 1, result: RtResult::PrimDispatch, writes_heap: true, fail_sentinel: None, barrier: BAR_PRIM },
    // The receive rows (Front C #1704's table; SF's C12: 11 of hello88's 12 exits happen inside a
    // suspended `recv_wait`). They read the inbound queue, so none is fetch-local; none admitted.
    //
    // `CallRt Send` (R-RT-SEND, Front C #1704). Source: `exports.rs:1940-1952`
    // `send_impl` (`os_thunk!`): `reds_left -= 1`, `scheduler::send(Some(p), dest, msg, false)`,
    // `badarg` through `fail` (CTX_EXC) on a bad destination. Footprint world: a message to
    // `self()` goes on the caller's inbound queue, which is the world's, and into its mailbox only by a
    // later fetch. collects false (the message is copied into the receiver, the caller's
    // heap is not allocated), suspends false (no trap / wait in `send_impl`; native targets and
    // WASI, where `port::port_message` drops `from`, `port.rs:2005-2011`: on the bare wasm reactor a
    // busy host port suspends the sender, `enqueue_command` -> `host_queue::send_host`), may_exit
    // false (no pending exit is read), fetch_local true (it does not read the inbound queue).
    RtEntry { key: NativeThunk::Send, kind: RtKind::RtSend, footprint: FP_WORLD,
        collects: false, ctx_writes: CTX_EXC, suspends: false, may_exit: false, admitted: true,
        fetch_local: true,
        args: 0, results: 0, result: RtResult::Own, writes_heap: false, fail_sentinel: None, barrier: 0 },
    RtEntry { key: NativeThunk::RecvPeek, kind: RtKind::RtRecv, footprint: FP_MAILBOX,
        collects: false, ctx_writes: 0, suspends: false, may_exit: true, admitted: false,
        fetch_local: false,
        args: 0, results: 0, result: RtResult::Own, writes_heap: false, fail_sentinel: None, barrier: 0 },
    RtEntry { key: NativeThunk::RecvNext, kind: RtKind::RtRecv, footprint: FP_MAILBOX,
        collects: false, ctx_writes: 0, suspends: false, may_exit: false, admitted: false,
        fetch_local: false,
        args: 0, results: 0, result: RtResult::Own, writes_heap: false, fail_sentinel: None, barrier: 0 },
    RtEntry { key: NativeThunk::RecvRemove, kind: RtKind::RtRecv, footprint: FP_MAILBOX,
        collects: false, ctx_writes: 0, suspends: false, may_exit: false, admitted: false,
        fetch_local: false,
        args: 0, results: 0, result: RtResult::Own, writes_heap: false, fail_sentinel: None, barrier: 0 },
    RtEntry { key: NativeThunk::RecvWait, kind: RtKind::RtRecv, footprint: FP_MAILBOX,
        collects: true, ctx_writes: 0, suspends: true, may_exit: true, admitted: false,
        fetch_local: false,
        args: 0, results: 0, result: RtResult::Own, writes_heap: false, fail_sentinel: None, barrier: 0 },
    // `ApplyMfa` (V1b CallRt rows, #1737): the dynamic `M:F(Args)`; fetch_local true (R-RT-ROW-DATA).
    // Called on the cut route only, as a tail call of at most 16 arguments, not 2 or 3 (`segprod::apply_mfa_tail`);
    // its call is matched with the source's by TAIL-APPLY-RUN.
    RtEntry { key: NativeThunk::ApplyMfa, kind: RtKind::Resolver, footprint: FP_WORLD,
        collects: true, ctx_writes: CTX_EXC, suspends: false, may_exit: true, admitted: true,
        fetch_local: true, args: 3, results: 1, result: RtResult::Resolver, writes_heap: true,
        fail_sentinel: Some(0), barrier: BAR_CALL_APPLY },
    // R-RT-BifCmp (`RowSem.termCmp`, the `SpecSign` kind): the term order's sign; it allocates,
    // collects, raises and suspends nothing and reads no pending exit. Called on the cut route only. The
    // segment producer has its own rule for it (T13, `RtResult::Own`: an `Own` row carries no calling-convention columns, `rt_entries_invariants`).
    RtEntry { key: NativeThunk::BifCmp, kind: RtKind::SpecSign, footprint: 0, collects: false,
        ctx_writes: 0, suspends: false, may_exit: false, admitted: true,
        fetch_local: true, args: 0, results: 0, result: RtResult::Own, writes_heap: false,
        fail_sentinel: None, barrier: 0 },
    // R-RT-BifAdd / R-RT-BifSub: the slow path of a term `+` / `-` (`beamrt_bif_add`, `beamrt_bif_sub`:
    // `exports.rs` `arith_helper!`, `bif::add` / `bif::sub`). The result is the specification's value
    // (`Prim.eval`), or `THE_NON_VALUE` with the exception fields written (`fail`). A number that is
    // no small integer is built from new words (`TermAlloc::alloc_words`: at the heap top, or in an
    // overflow fragment with the heap limit lowered), so the call writes the heap and never
    // collects; it fetches no signal, reads no pending exit and does not suspend (an `os_thunk`).
    RtEntry { key: NativeThunk::BifAdd, kind: RtKind::SpecValue, footprint: 0, collects: false,
        ctx_writes: CTX_EXC, suspends: false, may_exit: false, admitted: true,
        fetch_local: true, args: 2, results: 1, result: RtResult::Arith, writes_heap: true,
        fail_sentinel: Some(crate::abi::TERM_THE_NON_VALUE), barrier: BAR_ADD },
    RtEntry { key: NativeThunk::BifSub, kind: RtKind::SpecValue, footprint: 0, collects: false,
        ctx_writes: CTX_EXC, suspends: false, may_exit: false, admitted: true,
        fetch_local: true, args: 2, results: 1, result: RtResult::Arith, writes_heap: true,
        fail_sentinel: Some(crate::abi::TERM_THE_NON_VALUE), barrier: BAR_SUB },
    // Inline binary matching (`beamrt_bs_start_match_thunk` / `beamrt_bs_match_thunk`,
    // `exports.rs:2285,2299`, Front C `bs_match` PR 1; SF PR #2522): appended at indices 18–19 so
    // existing row indices 0..17 (`ApplyMfa`..`BifSub`) do not shift. Kept `admitted: false` until
    // PR 3 tightens `RowSem` post-state and wires `RtOutBs`, `CutRtOps`, and `CertifiedRtCalls`
    // (probes and `certcheck_mach` barrier plumbing landed in BsWeb PR 2).
    RtEntry { key: NativeThunk::BsStartMatch, kind: RtKind::RtBs, footprint: 0, collects: false,
        ctx_writes: 0, suspends: false, may_exit: false, admitted: false, fetch_local: true,
        args: 0, results: 0, result: RtResult::Own, writes_heap: false, fail_sentinel: None, barrier: 0 },
    RtEntry { key: NativeThunk::BsMatch, kind: RtKind::RtBs, footprint: 0, collects: true,
        ctx_writes: 0, suspends: false, may_exit: false, admitted: false, fetch_local: true,
        args: 0, results: 0, result: RtResult::Own, writes_heap: true, fail_sentinel: None, barrier: 0 },
    // `BifMul` (`beamrt_bif_mul`: `exports.rs` `trapping_arith_helper!`, `blocking_thunk!`):
    // `bignum::arithmetic` may yield (`Y_YIELD`, returning `BLOCK`) across calls on large
    // bignums (R-RT-SpecTrap, measured by `c15.py`); `collect_at_suspend` defers GC while
    // `p.trap.is_some()` (`gc.rs:1399`), and `collects: true` conservatively keeps safepoint roots
    // at the call site (`barrier_collects(B_MUL) == true`, `barrier_keeps_frame(B_MUL) == false`).
    RtEntry { key: NativeThunk::BifMul, kind: RtKind::SpecValue, footprint: 0, collects: true,
        ctx_writes: CTX_EXC, suspends: true, may_exit: false, admitted: true,
        fetch_local: true, args: 2, results: 1, result: RtResult::Arith, writes_heap: true,
        fail_sentinel: Some(crate::abi::TERM_THE_NON_VALUE), barrier: BAR_MUL },
];

/// One admitted primitive (R-RT-ROW-DATA, `ADMITTED_PRIMS`): the row of `CallRt Prim` for that
/// opcode. A `Query` fixes the columns it has no field for: no suspend, no exit, no world change
/// (`footprint` read-only), fetch-local, no failure sentinel (`prim_fail_sentinel`).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct AdmittedPrim {
    /// The serialized opcode, the `u32` `encode::serialize_prim` returns for the `PrimOp`
    /// variant. Admitting an opcode admits every payload of it, but a call pairs only with a
    /// source primitive of the same payload: the barrier's immediate is the whole descriptor
    /// (`encode::prim_key`) on both sides.
    pub code: u32,
    /// What the call leaves in `cret`.
    pub result: PrimResult,
    /// The primitive may collect (it allocates, or may).
    pub collects: bool,
    /// The source barrier (`BAR_*`) the producer pairs the call with.
    pub barrier: u32,
    /// The primitive uses `PRIM_BRANCH_ONLY` (returns `0` on failure without writing `CTX_EXC`,
    /// exposing `cret` as result 0 before `x_regs[0..nr]`).
    pub branch_only: bool,
}

/// The primitives `CallRt Prim` may run (R-RT-ROW-DATA), one row per opcode: the per-primitive rows
/// of the shared primitive thunk (`RtResult::PrimDispatch`), the one table of them. Mirrors
/// `proofs/BeamcProofs/Spec/F0Builtins.lean` (`primAdmitted`) line by line on the opcode;
/// `admitted_prims_match_the_lean_spec` compares them.
///
/// Adding a primitive (both files, same PR, same order):
/// - one row per opcode, ascending code, with `// PrimOp::Variant (owner)` here and
///   `code, -- PrimOp::Variant (owner)` in `primAdmitted`;
/// - only once SF's per-opcode differential class for it is closed (its evidence link goes in
///   R-RT-ROW-DATA with the row, and E reviews the row);
/// - a primitive that can fail (an exception in `ctx`, a sentinel in `cret`) needs a
///   `PrimResult` kind of its own with its sentinel in `prim_fail_sentinel`, not a `Query`;
/// - a collecting primitive (`may_create_offheap_binary`) waits for the collecting rows of the
///   runtime row family;
/// - changing this list changes the `mach-verify` extraction inputs: re-extract that slice.
pub const ADMITTED_PRIMS: [AdmittedPrim; 10] = [
    AdmittedPrim { code: 2, result: PrimResult::Query, collects: false, barrier: BAR_PRIM, branch_only: false }, // PrimOp::IsFunctionArity (V1b)
    AdmittedPrim { code: 8, result: PrimResult::Query, collects: false, barrier: BAR_PRIM, branch_only: false }, // PrimOp::HasMapFields (P3)
    AdmittedPrim { code: 10, result: PrimResult::XRegs(1), collects: true, barrier: BAR_PRIM, branch_only: false }, // PrimOp::UpdateRecord (P4)
    AdmittedPrim { code: 11, result: PrimResult::XRegsTail, collects: false, barrier: BAR_PRIM, branch_only: true }, // PrimOp::MapGetElements (P3)
    AdmittedPrim { code: 12, result: PrimResult::XRegs(1), collects: true, barrier: BAR_PRIM, branch_only: false }, // PrimOp::MapPutAssoc (P3)
    AdmittedPrim { code: 13, result: PrimResult::XRegs(1), collects: true, barrier: BAR_PRIM, branch_only: false }, // PrimOp::MapPutExact (P3)
    AdmittedPrim { code: 18, result: PrimResult::XRegs(3), collects: true, barrier: BAR_PRIM, branch_only: false }, // PrimOp::GetException (P2)
    // 19, `CatchValue`, stays out while the model erases stack traces (STACKTRACE-NIL): it puts the
    // real trace in the term it returns, `{'EXIT', {Reason, Trace}}`.
    AdmittedPrim { code: 22, result: PrimResult::XRegs(0), collects: false, barrier: BAR_PRIM, branch_only: false }, // PrimOp::ReRaise (P2)
    AdmittedPrim { code: 48, result: PrimResult::XRegs(1), collects: true, barrier: BAR_PRIM, branch_only: false }, // PrimOp::BsCreateBin (P2)
    AdmittedPrim { code: 49, result: PrimResult::Query, collects: false, barrier: BAR_PRIM, branch_only: false }, // PrimOp::NifStart (V1b)
];

/// Row `i` of `ADMITTED_PRIMS` (by value, as `rt_entry_at`).
fn admitted_prim_at(i: usize) -> AdmittedPrim {
    ADMITTED_PRIMS[i]
}

/// The row of primitive opcode `code`, if admitted: a scan of `ADMITTED_PRIMS` (the shape of
/// `rt_row`).
pub fn prim_row(code: u32) -> Option<AdmittedPrim> {
    let mut i = 0;
    loop {
        if i >= ADMITTED_PRIMS.len() {
            break None;
        }
        let e = admitted_prim_at(i);
        if e.code == code {
            break Some(e);
        }
        i += 1;
    }
}

/// Primitive opcode `code` is admitted (`ADMITTED_PRIMS`). A `match`, not `is_some` (the
/// extraction's subset).
#[allow(clippy::redundant_pattern_matching)]
pub fn prim_admitted(code: u32) -> bool {
    match prim_row(code) {
        Some(_) => true,
        None => false,
    }
}

/// The failure sentinel of a call of admitted primitive `r`: the `cret` value that signals an
/// exception. A `Query` has none: its answer is `cret`, `0` (false) included.
pub fn prim_fail_sentinel(r: AdmittedPrim) -> Option<u64> {
    match r.result {
        PrimResult::Query => None,
        PrimResult::XRegs(_) | PrimResult::XRegsTail => Some(0),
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
    /// `MakeFun { dst, callee, free }`: the free variables into `X(i)`, a call through the
    /// runtime-entry row of `MakeFun` (`RtResult::Fresh`), `dst` = its result in `CRET`.
    MakeFun,
    /// `TailCallFun { fun, args }`: the arguments into `X(i)`, a call through the row of
    /// `ApplyFun` (`RtResult::Resolver`), then `TailMfa`'s continuation (zero test, propagate,
    /// frame left, `TailJmpInd CRET`).
    TailFun,
    /// `ConstLiteral { dst, lit }` of a pointer literal (not an immediate): a run of moves, then
    /// `LeaSym d (Literal lit)`, `dst` = `d` (the literal's linked address, `env.syms (.Literal
    /// lit)`; its value is B3's `LitWordRepr`). Kinds the value proof does not cover (a map, an
    /// exported fun, a native record reachable from `lit`) are refused by the certificate check.
    ConstLit,
    /// `ConsHead { dst, list }` / `ConsTail { dst, list }` (`Term`): a run of moves, then
    /// `Load d, [r, off]` with `r` holding `list` and `off` the cell word's offset from the
    /// tagged pointer (`-TAG_PRIMARY_LIST` for the head, `8 - TAG_PRIMARY_LIST` for the tail),
    /// `dst` = `d`.
    ConsGet,
    /// `Switch { val, Exact, cases, default }` on a `Term`: a run of moves, one comparison per case
    /// in source order (`CmpRI r, ENC(key)` with `r` holding `val`, then `Jcc Eq L` to the case's
    /// edge or `Jcc Ne L` around it), then the default edge. (`TupleArity` is outside the table.)
    Switch,
}

pub const FORM_COUNT: usize = 18;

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
        Form::MakeFun => 13,
        Form::TailFun => 14,
        Form::ConstLit => 15,
        Form::ConsGet => 16,
        Form::Switch => 17,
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
        12 => "tail_direct",
        13 => "make_fun",
        14 => "tail_fun",
        15 => "const_lit",
        16 => "cons_get",
        _ => "switch",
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
    /// A call through a runtime-entry row (`row_call`): the row's calling convention, read
    /// off its `RtResult` (`A(0) = CTX` unless implicit; `Fresh`: `A(1) = XEntry(callee)`,
    /// `A(2) = arity - n`, `A(3) = n`, `X(i) ~ free i`; `Resolver`: `A(1) ~ fun`, `A(2) = n`,
    /// `X(i) ~ arg i`); roots of the owner's safepoint.
    Row(RtResult),
}

/// The row a `CallRt sym` calls through, if the certified build admits it: its calling
/// convention (`RtEntry.result`, V1b's column; one generic `CallRt` pattern per convention).
pub fn row_call(sym: RtSym) -> Option<RtResult> {
    match rt_row(NativeThunk::from_rt(sym)) {
        Some(e) => {
            if e.admitted && e.result != RtResult::Own {
                Some(e.result)
            } else {
                None
            }
        }
        None => None,
    }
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
    /// `LeaSym d (Literal lit)` of the form's `ConstLiteral { dst, lit }`: `d` = `dst`.
    LeaLit,
    /// `Load d, [r, off]` of the form's `ConsHead` / `ConsTail { dst, list }`: `r` holds `list`,
    /// `off` the cell word's; `d` = `dst`.
    LoadCons,
    /// `TailJmpFunc callee` with `A(i) ~ arg i`, `CTX` pinned, the frame left and the unsaved
    /// callee-saved registers intact.
    TailJmpFunc,
    /// The comparison chain of a `Switch`: per case `CmpRI r, ENC(key)` (`r ~ val`) and
    /// `Jcc Eq | Ne L`. The side where the words are equal is matched as the case's edge (`Moves`,
    /// `Edge`, `Barrier`); the other side continues the chain.
    Arms,
    /// The block edge of a `Jump`, or the default edge of a `Switch`: `Jmp target`, or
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
    Template {
        form: Form::MakeFun,
        elems: &[
            e(Pat::Moves),
            e(Pat::CallRt(RtSym::MakeFun, Sync::Row(RtResult::Fresh))),
        ],
        note: "at call: row MakeFun (Fresh): A(1)=XEntry(callee), A(2)=arity-n, A(3)=n, X(i) ~ free i, roots; after: CRET = dst",
    },
    Template {
        form: Form::TailFun,
        elems: &[
            e(Pat::Moves),
            e(Pat::CallRt(RtSym::ApplyFun, Sync::Row(RtResult::Resolver))),
            e(Pat::CmpCretZero),
            e(Pat::JccCold(Cond::Eq, Cold::Propagate)),
            framed(Pat::FrameExit),
            e(Pat::TailJmpIndResult),
            e(Pat::Barrier),
        ],
        note: "at call: row ApplyFun (Resolver): A(1) ~ fun, A(2)=n, X(i) ~ arg i, roots; at jump: CRET = result",
    },
    Template {
        form: Form::ConstLit,
        elems: &[e(Pat::Moves), e(Pat::LeaLit)],
        note: "LeaSym d (Literal lit); after: d = dst (a pointer literal's linked address)",
    },
    Template {
        form: Form::ConsGet,
        elems: &[e(Pat::Moves), e(Pat::LoadCons)],
        note: "Load d, [r ~ list, -1 (head) | 7 (tail)]; after: d = dst",
    },
    Template {
        form: Form::Switch,
        elems: &[e(Pat::Moves), e(Pat::Arms), e(Pat::Moves), e(Pat::Edge), e(Pat::Barrier)],
        note: "per case j in order: r ~ val, imm = ENC(key j), equal side is case j's edge; then the default edge (each edge as jump)",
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
        // The fun rows write the heap and `X(i)`, no frame slot (R-RT-MakeFun / R-RT-ApplyFun).
        Pat::CallRt(RtSym::MakeFun, _) | Pat::CallRt(RtSym::ApplyFun, _) => 0,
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
        Pat::CallRt(RtSym::MakeFun, _) => "CallRt MakeFun sp",
        Pat::CallRt(RtSym::ApplyFun, _) => "CallRt ApplyFun sp",
        Pat::CallRt(_, _) => "CallRt Yield sp",
        Pat::CallThunk(Thunk::CallBifDirect, _) => "CallFunc CallBifDirect sp",
        Pat::CallThunk(Thunk::ApplyMfaPacked, _) => "CallFunc ApplyMfaPacked sp",
        Pat::CmpCretZero => "CmpRI CRET,0",
        Pat::GrowStack => "GrowStack g (g >= FRAME)",
        Pat::JmpRejoin => "Jmp back",
        Pat::Arms => "(CmpRI r,ENC(key j); Jcc Eq|Ne -> edge j | rest)*",
        Pat::RetOperand => "Ret [R(0) ~ v]",
        Pat::RetResult => "Ret [R(0) = result]",
        Pat::RetNonValue => "Ret [R(0) = THE_NON_VALUE]",
        Pat::TailJmpIndResult => "TailJmpInd CRET",
        Pat::LeaLit => "LeaSym d,Literal(lit)",
        Pat::LoadCons => "Load d,[r ~ list, -1 | 7]",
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
