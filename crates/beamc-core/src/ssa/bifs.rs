//! OTP 29 BIF table: every `{M, F, A}` for which `erlang:is_builtin(M, F, A)` is true in an
//! OTP 29.1.2 emulator (all exported functions of every module on the code path + preloaded).
//!
//! Sorted bytewise by `(module, function)` then arity for binary search. A remote call to one
//! of these MFAs is lifted to `SsaInstr::CallBif` (implemented by `beamrt`), even when the
//! module is part of the closed world (its Erlang definition is only a stub).

use super::atoms::cmp_bytes;
use super::TypeTest;

pub const ATOM: u32 = 1;
pub const INT: u32 = 1 << 1;
pub const FLOAT: u32 = 1 << 2;
pub const NIL: u32 = 1 << 3;
pub const CONS: u32 = 1 << 4;
pub const TUPLE: u32 = 1 << 5;
pub const MAP: u32 = 1 << 6;
pub const FUN: u32 = 1 << 7;
/// A bitstring of whole bytes: a binary.
pub const BYTES: u32 = 1 << 8;
pub const PID: u32 = 1 << 9;
pub const PORT: u32 = 1 << 10;
pub const REF: u32 = 1 << 11;
pub const RECORD: u32 = 1 << 12;
/// Any other bitstring.
pub const PART: u32 = 1 << 13;
pub const BITS: u32 = BYTES | PART;
/// Every kind of term.
pub const ANY_BITS: u32 = (1 << 14) - 1;

/// What a built-in returns.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Ret {
    /// Any term.
    Any,
    /// Any value of these kinds.
    Kinds(u32),
    /// `true` or `false`.
    Bool,
    Predicate(Predicate),
    /// The size of a tuple, which can refine its arity when the result is tested.
    TupleSize,
    /// The size of a bitstring. Also accepts an internal match context.
    BitstringSize,
    /// It does not return.
    Never,
    /// `erlang:raise/3`: nor does it, unless the class or the stack trace is not one: `badarg`.
    Raise,
    /// A proper list of any terms; with at least one element.
    List,
    Cons,
    /// A pair of these kinds.
    Pair(u32, u32),
    /// `spawn_opt/4`: a process, and a monitor if one is asked for.
    SpawnOpt,
    /// The head or the tail of the argument.
    Hd,
    Tl,
    /// `element/2`, `setelement/3`, with a constant index.
    Element,
    SetElement,
    /// `tuple_to_list/1`: a list, of at least one element if the tuple has one.
    TupleToList,
    /// `list_to_tuple/1`.
    ListToTuple,
    /// `++/2`, `--/2`, `lists:reverse/2`.
    Append,
    Subtract,
    Reverse,
    /// One of the two arguments (`min/2`, `max/2`).
    Either,
    /// The value of a key of the map that is argument 1, 2 of `(Key, Map)`.
    MapValue,
    /// `maps:get/3`: that, or the default.
    MapValueOr,
    /// `maps:find/2`, `maps:take/2`.
    MapFind,
    MapTake,
    MapKeys,
    MapValues,
    MapToList,
    MapNew,
    MapPut,
    MapUpdate,
    MapMerge,
    /// The map that is argument 2 of `(Key, Map)`, or less of it.
    MapRemove,
    MapFromKeys,
    MapFromList,
    /// Elements of the list that is this argument, whatever the list ends in: a proper list, one
    /// that is only empty if the argument is, or one with the argument's end.
    Some(u8),
    All(u8),
    Rest(u8),
    /// `{Some, Some}`, `{Some, Rest}`.
    Partition(u8),
    Split(u8),
    /// `{value, Element} | false`.
    Search(u8),
    /// A proper list of argument 1.
    Repeat,
    Zip,
    /// `lists:unzip/1`.
    Unzip,
    /// The answers of the fun that is argument 0: in a list, only empty if argument 1 is.
    Mapped,
    /// Argument 1 if argument 2 may be empty, or the last answer of the fun; `lists:mapfoldl/3`
    /// with a pair as answer. Of a map an iterator may be given, a cons cell even if empty.
    Fold,
    MapFold,
    /// `maps:update_with/3`: the map that is argument 2, or that with an answer of the fun.
    MapAnswer,
    /// The map that is this argument, or part of it. The map of an iterator if it is one.
    MapSome(u8),
    /// `maps:map/2`: the keys of that map, with the answers of the fun that is argument 0.
    MapMapped,
    /// `erts_internal:map_next/3` of a map that is argument 1, asked for an iterator:
    /// `{Key, Value, {Key, Value, .. none or [Path | Map]}}`, or `none`.
    MapNext,
    /// `lists:keyfind/3`: a tuple with element `N`, or `false`.
    KeyFind,
}

/// What an argument was if the function returned: `0` says nothing, else its kinds; `LISTP`
/// says a proper list, `CONSP` one with an element.
pub(crate) const LISTP: u32 = 1 << 30;
pub(crate) const CONSP: u32 = 1 << 31;
pub(crate) const NUM: u32 = INT | FLOAT;

#[derive(Debug, Clone, Copy)]
pub struct Row {
    pub module: &'static str,
    pub function: &'static str,
    pub arity: u8,
    pub ret: Ret,
    pub args: [u32; 3],
    /// Whether beamrt provides an implementation, irrespective of the program's exports.
    pub(crate) runtime: bool,
}

pub(crate) const fn row(module: &'static str, function: &'static str, arity: u8, ret: Ret, args: [u32; 3], runtime: bool) -> Row {
    Row { module, function, arity, ret, args, runtime }
}

/// What the result of a boolean BIF says about its arguments.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Predicate {
    /// For multiple arguments, only a true result constrains the first argument.
    Type(TypeTest),
    /// A native record or a tuple representing a record. Only true constrains the argument.
    Record,
    Not,
    And,
    Or,
    Equal { exact: bool, negated: bool },
}

/// A map or an iterator of one: `{Key, Value, Next}`, `[Path | Map]` or `none`.
const ITER: u32 = MAP | TUPLE | CONS | ATOM;

#[derive(Clone, Copy)]
pub struct BifEntry {
    pub module: &'static str,
    pub function: &'static str,
    pub arity: u8,
}

const BIF_COUNT: usize = 559;

// Keep the two OTP lookup tables in their extracted shape. The compiler's type analysis
// indexes only the rows with explicit constraints. `Any` says every argument and result
// may be any Erlang term, and supplies no fact to the analysis.
macro_rules! bif_entries {
    (
        otp {
            $(($module:literal, $function:literal, $arity:literal) => $kind:ident $(($ret:expr, $args:expr))?,)+
        }
        beamrt {
            $(($rt_module:literal, $rt_function:literal, $rt_arity:literal) => $rt_kind:ident $(($rt_ret:expr, $rt_args:expr))?,)*
        }
        erlang {
            $(($lib_module:literal, $lib_function:literal, $lib_arity:literal) => ($lib_ret:expr, $lib_args:expr),)*
        }
    ) => {
        pub const BIFS: &[(&str, &str, u8)] = &[$(($module, $function, $arity)),+];

        const BIF_ROWS: [BifEntry; BIF_COUNT] = [
            $(BifEntry { module: $module, function: $function, arity: $arity }),+
        ];

        /// Declared signatures for the OTP BIFs and the additional beamrt registry entries.
        pub const BUILTIN_SIGNATURES: &[Row] = &[
            $(bif_entries!(@row $module, $function, $arity, $kind $(($ret, $args))?),)+
            $(bif_entries!(@row $rt_module, $rt_function, $rt_arity, $rt_kind $(($rt_ret, $rt_args))?),)*
        ];

        pub(crate) const TYPE_FACT_ROWS: &[Row] = &[
            $($(row($module, $function, $arity, $ret, $args, true),)?)+
            $($(row($rt_module, $rt_function, $rt_arity, $rt_ret, $rt_args, true),)?)*
            $(row($lib_module, $lib_function, $lib_arity, $lib_ret, $lib_args, false),)*
        ];
    };
    (@row $module:literal, $function:literal, $arity:literal, Any) => {
        row($module, $function, $arity, Ret::Any, [0; 3], true)
    };
    (@row $module:literal, $function:literal, $arity:literal, Typed($ret:expr, $args:expr)) => {
        row($module, $function, $arity, $ret, $args, true)
    };
}

bif_entries! {
    otp {
        ("atomics", "add", 3) => Any,
        ("atomics", "add_get", 3) => Any,
        ("atomics", "compare_exchange", 4) => Any,
        ("atomics", "exchange", 3) => Any,
        ("atomics", "get", 2) => Any,
        ("atomics", "info", 1) => Any,
        ("atomics", "put", 3) => Any,
        ("binary", "at", 2) => Any,
        ("binary", "compile_pattern", 1) => Any,
        ("binary", "copy", 1) => Any,
        ("binary", "copy", 2) => Any,
        ("binary", "decode_unsigned", 1) => Any,
        ("binary", "decode_unsigned", 2) => Any,
        ("binary", "encode_unsigned", 1) => Any,
        ("binary", "encode_unsigned", 2) => Any,
        ("binary", "first", 1) => Any,
        ("binary", "last", 1) => Any,
        ("binary", "list_to_bin", 1) => Any,
        ("binary", "longest_common_prefix", 1) => Any,
        ("binary", "longest_common_suffix", 1) => Any,
        ("binary", "match", 2) => Any,
        ("binary", "match", 3) => Any,
        ("binary", "matches", 2) => Any,
        ("binary", "matches", 3) => Any,
        ("binary", "part", 2) => Any,
        ("binary", "part", 3) => Any,
        ("binary", "referenced_byte_size", 1) => Any,
        ("binary", "split", 2) => Any,
        ("binary", "split", 3) => Any,
        ("code", "coverage_support", 0) => Any,
        ("code", "get_coverage", 2) => Any,
        ("code", "get_coverage_mode", 0) => Any,
        ("code", "get_coverage_mode", 1) => Any,
        ("code", "get_debug_info", 1) => Any,
        ("code", "reset_coverage", 1) => Any,
        ("code", "set_coverage_mode", 1) => Any,
        ("erl_ddll", "demonitor", 1) => Any,
        ("erl_ddll", "format_error_int", 1) => Any,
        ("erl_ddll", "info", 2) => Any,
        ("erl_ddll", "loaded_drivers", 0) => Any,
        ("erl_ddll", "monitor", 2) => Any,
        ("erl_ddll", "try_load", 3) => Any,
        ("erl_ddll", "try_unload", 2) => Any,
        ("erl_debugger", "breakpoint", 3) => Any,
        ("erl_debugger", "breakpoints", 1) => Any,
        ("erl_debugger", "breakpoints", 3) => Any,
        ("erl_debugger", "instrumentations", 0) => Any,
        ("erl_debugger", "peek_stack_frame_slot", 4) => Any,
        ("erl_debugger", "peek_xreg", 3) => Any,
        ("erl_debugger", "register", 1) => Any,
        ("erl_debugger", "stack_frames", 2) => Any,
        ("erl_debugger", "supported", 0) => Any,
        ("erl_debugger", "toggle_instrumentations", 1) => Any,
        ("erl_debugger", "unregister", 2) => Any,
        ("erl_debugger", "whereis", 0) => Any,
        ("erl_debugger", "xregs_count", 1) => Any,
        ("erlang", "!", 2) => Any,
        ("erlang", "*", 2) => Typed(Ret::Kinds(NUM), [NUM, NUM, 0]),
        ("erlang", "+", 1) => Typed(Ret::Kinds(NUM), [NUM, 0, 0]),
        ("erlang", "+", 2) => Typed(Ret::Kinds(NUM), [NUM, NUM, 0]),
        ("erlang", "++", 2) => Typed(Ret::Append, [LISTP, 0, 0]),
        ("erlang", "-", 1) => Typed(Ret::Kinds(NUM), [NUM, 0, 0]),
        ("erlang", "-", 2) => Typed(Ret::Kinds(NUM), [NUM, NUM, 0]),
        ("erlang", "--", 2) => Typed(Ret::Subtract, [LISTP, LISTP, 0]),
        ("erlang", "/", 2) => Typed(Ret::Kinds(FLOAT), [NUM, NUM, 0]),
        ("erlang", "/=", 2) => Typed(Ret::Predicate(Predicate::Equal { exact: false, negated: true }), [0, 0, 0]),
        ("erlang", "<", 2) => Typed(Ret::Bool, [0, 0, 0]),
        ("erlang", "=/=", 2) => Typed(Ret::Predicate(Predicate::Equal { exact: true, negated: true }), [0, 0, 0]),
        ("erlang", "=:=", 2) => Typed(Ret::Predicate(Predicate::Equal { exact: true, negated: false }), [0, 0, 0]),
        ("erlang", "=<", 2) => Typed(Ret::Bool, [0, 0, 0]),
        ("erlang", "==", 2) => Typed(Ret::Predicate(Predicate::Equal { exact: false, negated: false }), [0, 0, 0]),
        ("erlang", ">", 2) => Typed(Ret::Bool, [0, 0, 0]),
        ("erlang", ">=", 2) => Typed(Ret::Bool, [0, 0, 0]),
        ("erlang", "abs", 1) => Typed(Ret::Kinds(NUM), [NUM, 0, 0]),
        ("erlang", "adler32", 1) => Any,
        ("erlang", "adler32", 2) => Any,
        ("erlang", "adler32_combine", 3) => Any,
        ("erlang", "alias", 1) => Typed(Ret::Kinds(REF), [LISTP, 0, 0]),
        ("erlang", "and", 2) => Typed(Ret::Predicate(Predicate::And), [ATOM, ATOM, 0]),
        ("erlang", "append", 2) => Any,
        ("erlang", "append_element", 2) => Any,
        ("erlang", "apply", 2) => Any,
        ("erlang", "apply", 3) => Any,
        ("erlang", "atom_to_binary", 2) => Typed(Ret::Kinds(BYTES), [ATOM, 0, 0]),
        ("erlang", "atom_to_list", 1) => Typed(Ret::List, [ATOM, 0, 0]),
        ("erlang", "band", 2) => Typed(Ret::Kinds(INT), [INT, INT, 0]),
        ("erlang", "binary_part", 2) => Typed(Ret::Kinds(BYTES), [BITS, TUPLE, 0]),
        ("erlang", "binary_part", 3) => Typed(Ret::Kinds(BYTES), [BITS, INT, INT]),
        ("erlang", "binary_to_atom", 2) => Any,
        ("erlang", "binary_to_existing_atom", 2) => Any,
        ("erlang", "binary_to_float", 1) => Any,
        ("erlang", "binary_to_list", 1) => Typed(Ret::List, [BITS, 0, 0]),
        ("erlang", "binary_to_list", 3) => Typed(Ret::List, [BITS, INT, INT]),
        ("erlang", "binary_to_term", 1) => Any,
        ("erlang", "binary_to_term", 2) => Any,
        ("erlang", "bit_size", 1) => Typed(Ret::BitstringSize, [BITS, 0, 0]),
        ("erlang", "bitstring_to_list", 1) => Typed(Ret::List, [BITS, 0, 0]),
        ("erlang", "bnot", 1) => Typed(Ret::Kinds(INT), [INT, 0, 0]),
        ("erlang", "bor", 2) => Typed(Ret::Kinds(INT), [INT, INT, 0]),
        ("erlang", "bsl", 2) => Typed(Ret::Kinds(INT), [INT, INT, 0]),
        ("erlang", "bsr", 2) => Typed(Ret::Kinds(INT), [INT, INT, 0]),
        ("erlang", "bump_reductions", 1) => Any,
        ("erlang", "bxor", 2) => Typed(Ret::Kinds(INT), [INT, INT, 0]),
        ("erlang", "byte_size", 1) => Typed(Ret::BitstringSize, [BITS, 0, 0]),
        ("erlang", "call_on_load_function", 1) => Any,
        ("erlang", "cancel_timer", 1) => Any,
        ("erlang", "cancel_timer", 2) => Any,
        ("erlang", "ceil", 1) => Typed(Ret::Kinds(INT), [NUM, 0, 0]),
        ("erlang", "check_old_code", 1) => Any,
        ("erlang", "crc32", 1) => Any,
        ("erlang", "crc32", 2) => Any,
        ("erlang", "crc32_combine", 3) => Any,
        ("erlang", "date", 0) => Any,
        ("erlang", "decode_packet", 3) => Any,
        ("erlang", "delete_element", 2) => Any,
        ("erlang", "delete_module", 1) => Any,
        ("erlang", "demonitor", 1) => Any,
        ("erlang", "demonitor", 2) => Any,
        ("erlang", "display", 1) => Any,
        ("erlang", "display_string", 2) => Any,
        ("erlang", "dist_ctrl_get_data", 1) => Any,
        ("erlang", "dist_ctrl_get_data_notification", 1) => Any,
        ("erlang", "dist_ctrl_get_opt", 2) => Any,
        ("erlang", "dist_ctrl_input_handler", 2) => Any,
        ("erlang", "dist_ctrl_put_data", 2) => Any,
        ("erlang", "dist_ctrl_set_opt", 3) => Any,
        ("erlang", "dist_get_stat", 1) => Any,
        ("erlang", "div", 2) => Typed(Ret::Kinds(INT), [INT, INT, 0]),
        ("erlang", "dt_append_vm_tag_data", 1) => Any,
        ("erlang", "dt_get_tag", 0) => Any,
        ("erlang", "dt_get_tag_data", 0) => Any,
        ("erlang", "dt_prepend_vm_tag_data", 1) => Any,
        ("erlang", "dt_put_tag", 1) => Any,
        ("erlang", "dt_restore_tag", 1) => Any,
        ("erlang", "dt_spread_tag", 1) => Any,
        ("erlang", "element", 2) => Typed(Ret::Element, [INT, TUPLE, 0]),
        ("erlang", "erase", 0) => Any,
        ("erlang", "erase", 1) => Any,
        ("erlang", "error", 1) => Typed(Ret::Never, [0, 0, 0]),
        ("erlang", "error", 2) => Typed(Ret::Never, [0, 0, 0]),
        ("erlang", "error", 3) => Typed(Ret::Never, [0, 0, 0]),
        ("erlang", "exit", 1) => Typed(Ret::Never, [0, 0, 0]),
        ("erlang", "exit", 2) => Any,
        ("erlang", "exit", 3) => Any,
        ("erlang", "exit_signal", 2) => Any,
        ("erlang", "exit_signal", 3) => Any,
        ("erlang", "external_size", 1) => Any,
        ("erlang", "external_size", 2) => Any,
        ("erlang", "finish_after_on_load", 2) => Any,
        ("erlang", "finish_loading", 1) => Any,
        ("erlang", "float", 1) => Typed(Ret::Kinds(FLOAT), [NUM, 0, 0]),
        ("erlang", "float_to_binary", 1) => Any,
        ("erlang", "float_to_binary", 2) => Any,
        ("erlang", "float_to_list", 1) => Any,
        ("erlang", "float_to_list", 2) => Any,
        ("erlang", "floor", 1) => Typed(Ret::Kinds(INT), [NUM, 0, 0]),
        ("erlang", "fun_info", 2) => Any,
        ("erlang", "fun_info_mfa", 1) => Any,
        ("erlang", "fun_to_list", 1) => Any,
        ("erlang", "function_exported", 3) => Any,
        ("erlang", "get", 0) => Any,
        ("erlang", "get", 1) => Any,
        ("erlang", "get_keys", 0) => Any,
        ("erlang", "get_keys", 1) => Any,
        ("erlang", "get_module_info", 1) => Any,
        ("erlang", "get_module_info", 2) => Any,
        ("erlang", "group_leader", 0) => Any,
        ("erlang", "halt", 2) => Any,
        ("erlang", "has_prepared_code_on_load", 1) => Any,
        ("erlang", "hd", 1) => Typed(Ret::Hd, [CONS, 0, 0]),
        ("erlang", "hibernate", 3) => Any,
        ("erlang", "insert_element", 3) => Any,
        ("erlang", "integer_to_binary", 1) => Typed(Ret::Kinds(BYTES), [INT, 0, 0]),
        ("erlang", "integer_to_binary", 2) => Typed(Ret::Kinds(BYTES), [INT, INT, 0]),
        ("erlang", "integer_to_list", 1) => Typed(Ret::Cons, [INT, 0, 0]),
        ("erlang", "integer_to_list", 2) => Typed(Ret::Cons, [INT, INT, 0]),
        ("erlang", "iolist_size", 1) => Typed(Ret::Kinds(INT), [NIL | CONS | BITS, 0, 0]),
        ("erlang", "iolist_to_binary", 1) => Typed(Ret::Kinds(BYTES), [NIL | CONS | BITS, 0, 0]),
        ("erlang", "iolist_to_iovec", 1) => Any,
        ("erlang", "is_atom", 1) => Typed(Ret::Predicate(Predicate::Type(TypeTest::Atom)), [0, 0, 0]),
        ("erlang", "is_binary", 1) => Typed(Ret::Predicate(Predicate::Type(TypeTest::Binary)), [0, 0, 0]),
        ("erlang", "is_bitstring", 1) => Typed(Ret::Predicate(Predicate::Type(TypeTest::Bitstring)), [0, 0, 0]),
        ("erlang", "is_boolean", 1) => Typed(Ret::Predicate(Predicate::Type(TypeTest::Boolean)), [0, 0, 0]),
        ("erlang", "is_builtin", 3) => Any,
        ("erlang", "is_float", 1) => Typed(Ret::Predicate(Predicate::Type(TypeTest::Float)), [0, 0, 0]),
        ("erlang", "is_function", 1) => Typed(Ret::Predicate(Predicate::Type(TypeTest::Function)), [0, 0, 0]),
        ("erlang", "is_function", 2) => Typed(Ret::Predicate(Predicate::Type(TypeTest::Function)), [0, INT, 0]),
        ("erlang", "is_integer", 1) => Typed(Ret::Predicate(Predicate::Type(TypeTest::Integer)), [0, 0, 0]),
        ("erlang", "is_integer", 3) => Typed(Ret::Predicate(Predicate::Type(TypeTest::Integer)), [0, INT, INT]),
        ("erlang", "is_list", 1) => Typed(Ret::Predicate(Predicate::Type(TypeTest::List)), [0, 0, 0]),
        ("erlang", "is_map", 1) => Typed(Ret::Predicate(Predicate::Type(TypeTest::Map)), [0, 0, 0]),
        ("erlang", "is_map_key", 2) => Typed(Ret::Bool, [0, MAP, 0]),
        ("erlang", "is_number", 1) => Typed(Ret::Predicate(Predicate::Type(TypeTest::Number)), [0, 0, 0]),
        ("erlang", "is_pid", 1) => Typed(Ret::Predicate(Predicate::Type(TypeTest::Pid)), [0, 0, 0]),
        ("erlang", "is_port", 1) => Typed(Ret::Predicate(Predicate::Type(TypeTest::Port)), [0, 0, 0]),
        ("erlang", "is_process_alive", 1) => Any,
        ("erlang", "is_record", 1) => Typed(Ret::Predicate(Predicate::Record), [0, 0, 0]),
        ("erlang", "is_record", 2) => Typed(Ret::Predicate(Predicate::Record), [0, 0, 0]),
        ("erlang", "is_record", 3) => Typed(Ret::Predicate(Predicate::Record), [0, 0, 0]),
        ("erlang", "is_reference", 1) => Typed(Ret::Predicate(Predicate::Type(TypeTest::Reference)), [0, 0, 0]),
        ("erlang", "is_tuple", 1) => Typed(Ret::Predicate(Predicate::Type(TypeTest::Tuple)), [0, 0, 0]),
        ("erlang", "length", 1) => Typed(Ret::Kinds(INT), [LISTP, 0, 0]),
        ("erlang", "link", 1) => Any,
        ("erlang", "link", 2) => Any,
        ("erlang", "list_to_atom", 1) => Typed(Ret::Kinds(ATOM), [NIL | CONS, 0, 0]),
        ("erlang", "list_to_binary", 1) => Typed(Ret::Kinds(BYTES), [NIL | CONS, 0, 0]),
        ("erlang", "list_to_bitstring", 1) => Typed(Ret::Kinds(BITS), [NIL | CONS, 0, 0]),
        ("erlang", "list_to_existing_atom", 1) => Any,
        ("erlang", "list_to_float", 1) => Any,
        ("erlang", "list_to_pid", 1) => Any,
        ("erlang", "list_to_port", 1) => Any,
        ("erlang", "list_to_ref", 1) => Any,
        ("erlang", "list_to_tuple", 1) => Typed(Ret::ListToTuple, [LISTP, 0, 0]),
        ("erlang", "load_nif", 2) => Any,
        ("erlang", "loaded", 0) => Any,
        ("erlang", "localtime", 0) => Any,
        ("erlang", "localtime_to_universaltime", 2) => Any,
        ("erlang", "make_fun", 3) => Typed(Ret::Kinds(FUN), [ATOM, ATOM, INT]),
        ("erlang", "make_ref", 0) => Typed(Ret::Kinds(REF), [0, 0, 0]),
        ("erlang", "make_tuple", 2) => Any,
        ("erlang", "make_tuple", 3) => Any,
        ("erlang", "map_get", 2) => Typed(Ret::MapValue, [0, MAP, 0]),
        ("erlang", "map_size", 1) => Typed(Ret::Kinds(INT), [MAP, 0, 0]),
        ("erlang", "match_spec_test", 3) => Any,
        ("erlang", "max", 2) => Typed(Ret::Either, [0, 0, 0]),
        ("erlang", "md5", 1) => Any,
        ("erlang", "md5_final", 1) => Any,
        ("erlang", "md5_init", 0) => Any,
        ("erlang", "md5_update", 2) => Any,
        ("erlang", "min", 2) => Typed(Ret::Either, [0, 0, 0]),
        ("erlang", "module_loaded", 1) => Any,
        ("erlang", "monitor", 2) => Typed(Ret::Kinds(REF), [0, 0, 0]),
        ("erlang", "monitor", 3) => Typed(Ret::Kinds(REF), [0, 0, LISTP]),
        ("erlang", "monitor_node", 2) => Any,
        ("erlang", "monitor_node", 3) => Any,
        ("erlang", "monotonic_time", 0) => Typed(Ret::Kinds(INT), [0, 0, 0]),
        ("erlang", "monotonic_time", 1) => Any,
        ("erlang", "nif_error", 1) => Any,
        ("erlang", "nif_error", 2) => Any,
        ("erlang", "node", 0) => Typed(Ret::Kinds(ATOM), [0, 0, 0]),
        ("erlang", "node", 1) => Typed(Ret::Kinds(ATOM), [PID | PORT | REF, 0, 0]),
        ("erlang", "nodes", 0) => Any,
        ("erlang", "nodes", 1) => Any,
        ("erlang", "nodes", 2) => Any,
        ("erlang", "not", 1) => Typed(Ret::Predicate(Predicate::Not), [ATOM, 0, 0]),
        ("erlang", "now", 0) => Any,
        ("erlang", "or", 2) => Typed(Ret::Predicate(Predicate::Or), [ATOM, ATOM, 0]),
        ("erlang", "phash", 2) => Any,
        ("erlang", "phash2", 1) => Typed(Ret::Kinds(INT), [0, 0, 0]),
        ("erlang", "phash2", 2) => Typed(Ret::Kinds(INT), [0, 0, 0]),
        ("erlang", "pid_to_list", 1) => Any,
        ("erlang", "port_get_data", 1) => Any,
        ("erlang", "port_set_data", 2) => Any,
        ("erlang", "port_to_list", 1) => Any,
        ("erlang", "ports", 0) => Any,
        ("erlang", "posixtime_to_universaltime", 1) => Any,
        ("erlang", "pre_loaded", 0) => Any,
        ("erlang", "process_flag", 2) => Any,
        ("erlang", "process_info", 1) => Any,
        ("erlang", "process_info", 2) => Any,
        ("erlang", "processes", 0) => Any,
        ("erlang", "put", 2) => Any,
        ("erlang", "raise", 3) => Typed(Ret::Raise, [0, 0, 0]),
        ("erlang", "read_timer", 1) => Any,
        ("erlang", "read_timer", 2) => Any,
        ("erlang", "ref_to_list", 1) => Any,
        ("erlang", "register", 2) => Any,
        ("erlang", "registered", 0) => Any,
        ("erlang", "rem", 2) => Typed(Ret::Kinds(INT), [INT, INT, 0]),
        ("erlang", "resume_process", 1) => Any,
        ("erlang", "round", 1) => Typed(Ret::Kinds(INT), [NUM, 0, 0]),
        ("erlang", "self", 0) => Typed(Ret::Kinds(PID), [0, 0, 0]),
        ("erlang", "send", 2) => Any,
        ("erlang", "send", 3) => Any,
        ("erlang", "send_after", 3) => Any,
        ("erlang", "send_after", 4) => Any,
        ("erlang", "seq_trace", 2) => Any,
        ("erlang", "seq_trace_info", 1) => Any,
        ("erlang", "seq_trace_print", 1) => Any,
        ("erlang", "seq_trace_print", 2) => Any,
        ("erlang", "setelement", 3) => Typed(Ret::SetElement, [INT, TUPLE, 0]),
        ("erlang", "setnode", 2) => Any,
        ("erlang", "size", 1) => Typed(Ret::Kinds(INT), [TUPLE | BITS, 0, 0]),
        ("erlang", "spawn", 3) => Typed(Ret::Kinds(PID), [ATOM, ATOM, LISTP]),
        ("erlang", "spawn_link", 3) => Typed(Ret::Kinds(PID), [ATOM, ATOM, LISTP]),
        ("erlang", "spawn_opt", 4) => Typed(Ret::SpawnOpt, [ATOM, ATOM, LISTP]),
        ("erlang", "spawn_request_abandon", 1) => Any,
        ("erlang", "split_binary", 2) => Typed(Ret::Pair(BITS, BITS), [BITS, INT, 0]),
        ("erlang", "start_timer", 3) => Any,
        ("erlang", "start_timer", 4) => Any,
        ("erlang", "statistics", 1) => Any,
        ("erlang", "subtract", 2) => Any,
        ("erlang", "system_flag", 2) => Any,
        ("erlang", "system_info", 1) => Any,
        ("erlang", "system_monitor", 0) => Any,
        ("erlang", "system_monitor", 1) => Any,
        ("erlang", "system_monitor", 2) => Any,
        ("erlang", "system_profile", 0) => Any,
        ("erlang", "system_profile", 2) => Any,
        ("erlang", "system_time", 0) => Any,
        ("erlang", "system_time", 1) => Any,
        ("erlang", "term_to_binary", 1) => Typed(Ret::Kinds(BYTES), [0, 0, 0]),
        ("erlang", "term_to_binary", 2) => Typed(Ret::Kinds(BYTES), [0, 0, 0]),
        ("erlang", "term_to_iovec", 1) => Any,
        ("erlang", "term_to_iovec", 2) => Any,
        ("erlang", "throw", 1) => Typed(Ret::Never, [0, 0, 0]),
        ("erlang", "time", 0) => Any,
        ("erlang", "time_offset", 0) => Any,
        ("erlang", "time_offset", 1) => Any,
        ("erlang", "timestamp", 0) => Any,
        ("erlang", "tl", 1) => Typed(Ret::Tl, [CONS, 0, 0]),
        ("erlang", "trace_delivered", 1) => Any,
        ("erlang", "trace_info", 2) => Any,
        ("erlang", "trunc", 1) => Typed(Ret::Kinds(INT), [NUM, 0, 0]),
        ("erlang", "tuple_size", 1) => Typed(Ret::TupleSize, [TUPLE, 0, 0]),
        ("erlang", "tuple_to_list", 1) => Typed(Ret::TupleToList, [TUPLE, 0, 0]),
        ("erlang", "unalias", 1) => Any,
        ("erlang", "unique_integer", 0) => Typed(Ret::Kinds(INT), [0, 0, 0]),
        ("erlang", "unique_integer", 1) => Typed(Ret::Kinds(INT), [0, 0, 0]),
        ("erlang", "universaltime", 0) => Any,
        ("erlang", "universaltime_to_localtime", 1) => Any,
        ("erlang", "universaltime_to_posixtime", 1) => Any,
        ("erlang", "unlink", 1) => Any,
        ("erlang", "unregister", 1) => Any,
        ("erlang", "whereis", 1) => Any,
        ("erlang", "xor", 2) => Typed(Ret::Bool, [ATOM, ATOM, 0]),
        ("erlang", "yield", 0) => Any,
        ("error_logger", "warning_map", 0) => Any,
        ("erts_debug", "breakpoint", 2) => Any,
        ("erts_debug", "copy_shared", 2) => Any,
        ("erts_debug", "dirty", 3) => Any,
        ("erts_debug", "dirty_cpu", 2) => Any,
        ("erts_debug", "dirty_io", 2) => Any,
        ("erts_debug", "disassemble", 1) => Any,
        ("erts_debug", "dist_ext_to_term", 2) => Any,
        ("erts_debug", "flat_size", 1) => Any,
        ("erts_debug", "get_internal_state", 1) => Any,
        ("erts_debug", "instructions", 0) => Any,
        ("erts_debug", "interpreter_size", 0) => Any,
        ("erts_debug", "lcnt_clear", 0) => Any,
        ("erts_debug", "lcnt_collect", 0) => Any,
        ("erts_debug", "lcnt_control", 1) => Any,
        ("erts_debug", "lcnt_control", 2) => Any,
        ("erts_debug", "map_info", 1) => Any,
        ("erts_debug", "same", 2) => Any,
        ("erts_debug", "set_internal_state", 2) => Any,
        ("erts_debug", "size_shared", 1) => Any,
        ("erts_debug", "unaligned_bitstring", 2) => Any,
        ("erts_internal", "abort_pending_connection", 2) => Any,
        ("erts_internal", "atomics_new", 2) => Any,
        ("erts_internal", "beamfile_chunk", 2) => Any,
        ("erts_internal", "beamfile_module_md5", 1) => Any,
        ("erts_internal", "binary_to_integer", 2) => Any,
        ("erts_internal", "check_dirty_process_code", 2) => Any,
        ("erts_internal", "check_process_code", 1) => Any,
        ("erts_internal", "cmp_term", 2) => Any,
        ("erts_internal", "counters_add", 3) => Any,
        ("erts_internal", "counters_get", 2) => Any,
        ("erts_internal", "counters_info", 1) => Any,
        ("erts_internal", "counters_new", 1) => Any,
        ("erts_internal", "counters_put", 3) => Any,
        ("erts_internal", "create_dist_channel", 3) => Any,
        ("erts_internal", "dirty_process_handle_signals", 1) => Any,
        ("erts_internal", "dist_spawn_request", 4) => Any,
        ("erts_internal", "erase_persistent_terms", 0) => Any,
        ("erts_internal", "ets_lookup_binary_info", 2) => Any,
        ("erts_internal", "ets_raw_first", 1) => Any,
        ("erts_internal", "ets_raw_next", 2) => Any,
        ("erts_internal", "ets_super_user", 1) => Any,
        ("erts_internal", "garbage_collect", 1) => Any,
        ("erts_internal", "gather_alloc_histograms", 1) => Any,
        ("erts_internal", "gather_carrier_info", 1) => Any,
        ("erts_internal", "get_creation", 0) => Any,
        ("erts_internal", "get_dflags", 0) => Any,
        ("erts_internal", "group_leader", 2) => Any,
        ("erts_internal", "group_leader", 3) => Any,
        ("erts_internal", "is_process_alive", 2) => Any,
        ("erts_internal", "is_process_executing_dirty", 1) => Any,
        ("erts_internal", "is_system_process", 1) => Any,
        ("erts_internal", "list_to_integer", 2) => Any,
        ("erts_internal", "map_hashmap_children", 1) => Any,
        ("erts_internal", "map_next", 3) => Typed(Ret::MapNext, [0, MAP, NIL | CONS | ATOM]),
        ("erts_internal", "map_to_tuple_keys", 1) => Any,
        ("erts_internal", "new_connection", 1) => Any,
        ("erts_internal", "no_aux_work_threads", 0) => Any,
        ("erts_internal", "notify_breakpoint_hit", 3) => Any,
        ("erts_internal", "open_port", 2) => Any,
        ("erts_internal", "perf_counter_unit", 0) => Any,
        ("erts_internal", "port_call", 3) => Any,
        ("erts_internal", "port_close", 1) => Any,
        ("erts_internal", "port_command", 3) => Any,
        ("erts_internal", "port_connect", 2) => Any,
        ("erts_internal", "port_control", 3) => Any,
        ("erts_internal", "port_info", 1) => Any,
        ("erts_internal", "port_info", 2) => Any,
        ("erts_internal", "prepare_loading", 2) => Any,
        ("erts_internal", "process_display", 2) => Any,
        ("erts_internal", "process_flag", 3) => Any,
        ("erts_internal", "processes_next", 1) => Any,
        ("erts_internal", "purge_module", 2) => Any,
        ("erts_internal", "request_system_task", 3) => Any,
        ("erts_internal", "request_system_task", 4) => Any,
        ("erts_internal", "scheduler_wall_time", 1) => Any,
        ("erts_internal", "spawn_request", 4) => Any,
        ("erts_internal", "spawn_system_process", 3) => Any,
        ("erts_internal", "suspend_process", 2) => Any,
        ("erts_internal", "system_check", 1) => Any,
        ("erts_internal", "system_monitor", 1) => Any,
        ("erts_internal", "system_monitor", 3) => Any,
        ("erts_internal", "term_to_string", 2) => Any,
        ("erts_internal", "term_type", 1) => Any,
        ("erts_internal", "time_unit", 0) => Any,
        ("erts_internal", "trace", 3) => Any,
        ("erts_internal", "trace", 4) => Any,
        ("erts_internal", "trace_info", 3) => Any,
        ("erts_internal", "trace_pattern", 3) => Any,
        ("erts_internal", "trace_pattern", 4) => Any,
        ("erts_internal", "trace_session_create", 3) => Any,
        ("erts_internal", "trace_session_destroy", 1) => Any,
        ("erts_literal_area_collector", "release_area_switch", 0) => Any,
        ("erts_literal_area_collector", "send_copy_request", 3) => Any,
        ("erts_trace_cleaner", "check", 0) => Any,
        ("erts_trace_cleaner", "send_trace_clean_signal", 1) => Any,
        ("ets", "delete", 1) => Any,
        ("ets", "delete", 2) => Any,
        ("ets", "delete_object", 2) => Any,
        ("ets", "first", 1) => Any,
        ("ets", "first_lookup", 1) => Any,
        ("ets", "give_away", 3) => Any,
        ("ets", "info", 1) => Any,
        ("ets", "info", 2) => Any,
        ("ets", "insert", 2) => Any,
        ("ets", "insert_new", 2) => Any,
        ("ets", "internal_delete_all", 2) => Any,
        ("ets", "internal_request_all", 0) => Any,
        ("ets", "internal_select_delete", 2) => Any,
        ("ets", "is_compiled_ms", 1) => Any,
        ("ets", "last", 1) => Any,
        ("ets", "last_lookup", 1) => Any,
        ("ets", "lookup", 2) => Any,
        ("ets", "lookup_element", 3) => Any,
        ("ets", "lookup_element", 4) => Any,
        ("ets", "match", 1) => Any,
        ("ets", "match", 2) => Any,
        ("ets", "match", 3) => Any,
        ("ets", "match_object", 1) => Any,
        ("ets", "match_object", 2) => Any,
        ("ets", "match_object", 3) => Any,
        ("ets", "match_spec_compile", 1) => Any,
        ("ets", "match_spec_run_r", 3) => Any,
        ("ets", "member", 2) => Any,
        ("ets", "new", 2) => Any,
        ("ets", "next", 2) => Any,
        ("ets", "next_lookup", 2) => Any,
        ("ets", "prev", 2) => Any,
        ("ets", "prev_lookup", 2) => Any,
        ("ets", "rename", 2) => Any,
        ("ets", "safe_fixtable", 2) => Any,
        ("ets", "select", 1) => Any,
        ("ets", "select", 2) => Any,
        ("ets", "select", 3) => Any,
        ("ets", "select_count", 2) => Any,
        ("ets", "select_replace", 2) => Any,
        ("ets", "select_reverse", 1) => Any,
        ("ets", "select_reverse", 2) => Any,
        ("ets", "select_reverse", 3) => Any,
        ("ets", "setopts", 2) => Any,
        ("ets", "slot", 2) => Any,
        ("ets", "take", 2) => Any,
        ("ets", "update_counter", 3) => Any,
        ("ets", "update_counter", 4) => Any,
        ("ets", "update_element", 3) => Any,
        ("ets", "update_element", 4) => Any,
        ("ets", "whereis", 1) => Any,
        ("file", "native_name_encoding", 0) => Any,
        ("io", "printable_range", 0) => Any,
        ("lists", "keyfind", 3) => Typed(Ret::KeyFind, [0, INT, NIL | CONS]),
        ("lists", "keymember", 3) => Typed(Ret::Bool, [0, INT, NIL | CONS]),
        ("lists", "keysearch", 3) => Any,
        ("lists", "member", 2) => Typed(Ret::Bool, [0, NIL | CONS, 0]),
        ("lists", "reverse", 2) => Typed(Ret::Reverse, [LISTP, 0, 0]),
        ("maps", "find", 2) => Typed(Ret::MapFind, [0, MAP, 0]),
        ("maps", "from_keys", 2) => Typed(Ret::MapFromKeys, [LISTP, 0, 0]),
        ("maps", "from_list", 1) => Typed(Ret::MapFromList, [LISTP, 0, 0]),
        ("maps", "get", 2) => Typed(Ret::MapValue, [0, MAP, 0]),
        ("maps", "is_key", 2) => Typed(Ret::Bool, [0, MAP, 0]),
        ("maps", "keys", 1) => Typed(Ret::MapKeys, [MAP, 0, 0]),
        ("maps", "merge", 2) => Typed(Ret::MapMerge, [MAP, MAP, 0]),
        ("maps", "put", 3) => Typed(Ret::MapPut, [0, 0, MAP]),
        ("maps", "remove", 2) => Typed(Ret::MapRemove, [0, MAP, 0]),
        ("maps", "take", 2) => Typed(Ret::MapTake, [0, MAP, 0]),
        ("maps", "update", 3) => Typed(Ret::MapUpdate, [0, 0, MAP]),
        ("maps", "values", 1) => Typed(Ret::MapValues, [MAP, 0, 0]),
        ("math", "acos", 1) => Typed(Ret::Kinds(FLOAT), [NUM, 0, 0]),
        ("math", "acosh", 1) => Typed(Ret::Kinds(FLOAT), [NUM, 0, 0]),
        ("math", "asin", 1) => Typed(Ret::Kinds(FLOAT), [NUM, 0, 0]),
        ("math", "asinh", 1) => Typed(Ret::Kinds(FLOAT), [NUM, 0, 0]),
        ("math", "atan", 1) => Typed(Ret::Kinds(FLOAT), [NUM, 0, 0]),
        ("math", "atan2", 2) => Typed(Ret::Kinds(FLOAT), [NUM, NUM, 0]),
        ("math", "atanh", 1) => Typed(Ret::Kinds(FLOAT), [NUM, 0, 0]),
        ("math", "ceil", 1) => Typed(Ret::Kinds(FLOAT), [NUM, 0, 0]),
        ("math", "cos", 1) => Typed(Ret::Kinds(FLOAT), [NUM, 0, 0]),
        ("math", "cosh", 1) => Typed(Ret::Kinds(FLOAT), [NUM, 0, 0]),
        ("math", "erf", 1) => Typed(Ret::Kinds(FLOAT), [NUM, 0, 0]),
        ("math", "erfc", 1) => Typed(Ret::Kinds(FLOAT), [NUM, 0, 0]),
        ("math", "exp", 1) => Typed(Ret::Kinds(FLOAT), [NUM, 0, 0]),
        ("math", "floor", 1) => Typed(Ret::Kinds(FLOAT), [NUM, 0, 0]),
        ("math", "fmod", 2) => Typed(Ret::Kinds(FLOAT), [NUM, NUM, 0]),
        ("math", "log", 1) => Typed(Ret::Kinds(FLOAT), [NUM, 0, 0]),
        ("math", "log10", 1) => Typed(Ret::Kinds(FLOAT), [NUM, 0, 0]),
        ("math", "log2", 1) => Typed(Ret::Kinds(FLOAT), [NUM, 0, 0]),
        ("math", "pow", 2) => Typed(Ret::Kinds(FLOAT), [NUM, NUM, 0]),
        ("math", "sin", 1) => Typed(Ret::Kinds(FLOAT), [NUM, 0, 0]),
        ("math", "sinh", 1) => Typed(Ret::Kinds(FLOAT), [NUM, 0, 0]),
        ("math", "sqrt", 1) => Typed(Ret::Kinds(FLOAT), [NUM, 0, 0]),
        ("math", "tan", 1) => Typed(Ret::Kinds(FLOAT), [NUM, 0, 0]),
        ("math", "tanh", 1) => Typed(Ret::Kinds(FLOAT), [NUM, 0, 0]),
        ("net_kernel", "dflag_unicode_io", 1) => Any,
        ("os", "env", 0) => Any,
        ("os", "getenv", 1) => Any,
        ("os", "getpid", 0) => Any,
        ("os", "perf_counter", 0) => Any,
        ("os", "putenv", 2) => Any,
        ("os", "set_signal", 2) => Any,
        ("os", "system_time", 0) => Any,
        ("os", "system_time", 1) => Any,
        ("os", "timestamp", 0) => Any,
        ("os", "unsetenv", 1) => Any,
        ("persistent_term", "erase", 1) => Any,
        ("persistent_term", "get", 0) => Any,
        ("persistent_term", "get", 1) => Any,
        ("persistent_term", "get", 2) => Any,
        ("persistent_term", "info", 0) => Any,
        ("persistent_term", "put", 2) => Any,
        ("persistent_term", "put_new", 2) => Any,
        ("prim_file", "internal_name2native", 1) => Any,
        ("prim_file", "internal_native2name", 1) => Any,
        ("prim_file", "internal_normalize_utf8", 1) => Any,
        ("prim_file", "is_translatable", 1) => Any,
        ("re", "compile", 1) => Any,
        ("re", "compile", 2) => Any,
        ("re", "import", 1) => Any,
        ("re", "inspect", 2) => Any,
        ("re", "internal_run", 4) => Any,
        ("re", "run", 2) => Any,
        ("re", "run", 3) => Any,
        ("re", "version", 0) => Any,
        ("records", "create", 4) => Any,
        ("records", "get", 2) => Any,
        ("records", "get_definition", 2) => Any,
        ("records", "get_field_names", 1) => Any,
        ("records", "get_module", 1) => Any,
        ("records", "get_name", 1) => Any,
        ("records", "is_exported", 1) => Any,
        ("records", "update", 4) => Any,
        ("string", "list_to_float", 1) => Any,
        ("unicode", "bin_is_7bit", 1) => Any,
        ("unicode", "characters_to_binary", 2) => Any,
        ("unicode", "characters_to_list", 2) => Any,
    }
    // Additional beamrt registrations, including the Wasm-only BIFs.
    beamrt {
        ("atomics", "new", 2) => Any,
        ("atomics", "sub", 3) => Any,
        ("atomics", "sub_get", 3) => Any,
        ("beamc_rt", "scope_info", 1) => Any,
        ("beamc_rt", "scope_start", 3) => Any,
        ("beamc_rt", "scope_stop", 1) => Any,
        ("binary", "bin_to_list", 1) => Any,
        ("binary", "bin_to_list", 2) => Any,
        ("binary", "bin_to_list", 3) => Any,
        ("binary", "replace", 3) => Any,
        ("binary", "replace", 4) => Any,
        ("code", "ensure_loaded", 1) => Any,
        ("code", "get_mode", 0) => Any,
        ("code", "get_path", 0) => Any,
        ("code", "is_loaded", 1) => Any,
        ("code", "lib_dir", 1) => Any,
        ("code", "load_binary", 3) => Any,
        ("code", "priv_dir", 1) => Any,
        ("code", "purge", 1) => Any,
        ("code", "which", 1) => Any,
        ("counters", "add", 3) => Any,
        ("counters", "get", 2) => Any,
        ("counters", "info", 1) => Any,
        ("counters", "new", 2) => Any,
        ("counters", "put", 3) => Any,
        ("counters", "sub", 3) => Any,
        ("crypto", "exor", 2) => Any,
        ("crypto", "generate_key", 2) => Any,
        ("crypto", "hash", 2) => Any,
        ("crypto", "hash_equals", 2) => Any,
        ("crypto", "hash_final", 1) => Any,
        ("crypto", "hash_init", 1) => Any,
        ("crypto", "hash_update", 2) => Any,
        ("crypto", "mac", 4) => Any,
        ("crypto", "sign", 4) => Any,
        ("crypto", "strong_rand_bytes", 1) => Any,
        ("crypto", "verify", 5) => Any,
        ("erlang", "alias", 0) => Typed(Ret::Kinds(REF), [0, 0, 0]),
        ("erlang", "atom_to_binary", 1) => Typed(Ret::Kinds(BYTES), [ATOM, 0, 0]),
        ("erlang", "binary_to_atom", 1) => Any,
        ("erlang", "binary_to_existing_atom", 1) => Any,
        ("erlang", "binary_to_integer", 1) => Typed(Ret::Kinds(INT), [BITS, 0, 0]),
        ("erlang", "binary_to_integer", 2) => Typed(Ret::Kinds(INT), [BITS, INT, 0]),
        ("erlang", "convert_time_unit", 3) => Typed(Ret::Kinds(INT), [0, 0, 0]),
        ("erlang", "display_string", 1) => Any,
        ("erlang", "fun_info", 1) => Any,
        ("erlang", "garbage_collect", 0) => Any,
        ("erlang", "garbage_collect", 1) => Any,
        ("erlang", "garbage_collect", 2) => Any,
        ("erlang", "group_leader", 2) => Any,
        ("erlang", "halt", 0) => Any,
        ("erlang", "halt", 1) => Any,
        ("erlang", "hibernate", 0) => Any,
        ("erlang", "list_to_integer", 1) => Typed(Ret::Kinds(INT), [CONSP, 0, 0]),
        ("erlang", "list_to_integer", 2) => Typed(Ret::Kinds(INT), [CONSP, INT, 0]),
        ("erlang", "localtime_to_universaltime", 1) => Any,
        ("erlang", "memory", 0) => Any,
        ("erlang", "memory", 1) => Any,
        ("erlang", "open_port", 2) => Any,
        ("erlang", "port_close", 1) => Any,
        ("erlang", "port_command", 2) => Any,
        ("erlang", "port_command", 3) => Any,
        ("erlang", "port_connect", 2) => Any,
        ("erlang", "port_control", 3) => Any,
        ("erlang", "port_info", 1) => Any,
        ("erlang", "port_info", 2) => Any,
        ("erlang", "spawn", 1) => Typed(Ret::Kinds(PID), [FUN, 0, 0]),
        ("erlang", "spawn", 2) => Typed(Ret::Kinds(PID), [ATOM, FUN, 0]),
        ("erlang", "spawn", 4) => Any,
        ("erlang", "spawn_link", 1) => Typed(Ret::Kinds(PID), [FUN, 0, 0]),
        ("erlang", "spawn_link", 2) => Typed(Ret::Kinds(PID), [ATOM, FUN, 0]),
        ("erlang", "spawn_link", 4) => Any,
        ("erlang", "spawn_monitor", 1) => Typed(Ret::Pair(PID, REF), [FUN, 0, 0]),
        ("erlang", "spawn_monitor", 2) => Typed(Ret::Pair(PID, REF), [ATOM, FUN, 0]),
        ("erlang", "spawn_monitor", 3) => Typed(Ret::Pair(PID, REF), [ATOM, ATOM, LISTP]),
        ("erlang", "spawn_monitor", 4) => Any,
        ("erlang", "spawn_opt", 2) => Any,
        ("erlang", "spawn_opt", 3) => Any,
        ("erlang", "spawn_opt", 5) => Any,
        ("erlang", "spawn_request", 1) => Typed(Ret::Kinds(REF), [0, 0, 0]),
        ("erlang", "spawn_request", 2) => Typed(Ret::Kinds(REF), [0, 0, 0]),
        ("erlang", "spawn_request", 3) => Typed(Ret::Kinds(REF), [0, 0, 0]),
        ("erlang", "spawn_request", 4) => Typed(Ret::Kinds(REF), [0, 0, 0]),
        ("erlang", "spawn_request", 5) => Typed(Ret::Kinds(REF), [0, 0, 0]),
        ("erlang", "suspend_process", 1) => Any,
        ("erts_debug", "alloc_blocks_size", 1) => Any,
        ("erts_internal", "mc_iterator", 1) => Any,
        ("erts_internal", "mc_refill", 1) => Any,
        ("ets", "all", 0) => Any,
        ("ets", "delete_all_objects", 1) => Any,
        ("ets", "select_delete", 2) => Any,
        ("ets", "tab2list", 1) => Any,
        ("init", "fetch_loaded", 0) => Any,
        ("init", "get_argument", 1) => Any,
        ("init", "get_arguments", 0) => Any,
        ("init", "get_plain_arguments", 0) => Any,
        ("lists", "reverse", 1) => Typed(Ret::All(0), [LISTP, 0, 0]),
        ("maps", "get", 3) => Typed(Ret::MapValueOr, [0, MAP, 0]),
        ("maps", "new", 0) => Typed(Ret::MapNew, [0, 0, 0]),
        ("maps", "size", 1) => Typed(Ret::Kinds(INT), [MAP, 0, 0]),
        ("maps", "to_list", 1) => Typed(Ret::MapToList, [ITER, 0, 0]),
        ("math", "pi", 0) => Any,
        ("math", "tau", 0) => Any,
        ("os", "getenv", 0) => Any,
        ("os", "getenv", 2) => Any,
        ("os", "type", 0) => Any,
        ("prim_inet", "send", 2) => Any,
        ("prim_inet", "send", 3) => Any,
        ("prim_tty", "isatty", 1) => Any,
        ("re", "replace", 3) => Any,
        ("re", "replace", 4) => Any,
        ("re", "split", 2) => Any,
        ("re", "split", 3) => Any,
        ("unicode", "characters_to_binary", 1) => Any,
        ("unicode", "characters_to_binary", 3) => Any,
        ("unicode", "characters_to_list", 1) => Any,
    }
    // Summaries that the type checker must verify against the Erlang function body.
    erlang {
        ("lists", "append", 2) => (Ret::Append, [LISTP, 0, 0]),
        ("lists", "droplast", 1) => (Ret::Some(0), [LISTP, 0, 0]),
        ("lists", "dropwhile", 2) => (Ret::Rest(1), [0, NIL | CONS, 0]),
        ("lists", "duplicate", 2) => (Ret::Repeat, [INT, 0, 0]),
        ("lists", "filter", 2) => (Ret::Some(1), [0, LISTP, 0]),
        ("lists", "foldl", 3) => (Ret::Fold, [0, 0, LISTP]),
        ("lists", "foldr", 3) => (Ret::Fold, [0, 0, LISTP]),
        ("lists", "map", 2) => (Ret::Mapped, [0, LISTP, 0]),
        ("lists", "mapfoldl", 3) => (Ret::MapFold, [0, 0, LISTP]),
        ("lists", "mapfoldr", 3) => (Ret::MapFold, [0, 0, LISTP]),
        ("lists", "partition", 2) => (Ret::Partition(1), [0, LISTP, 0]),
        ("lists", "search", 2) => (Ret::Search(1), [0, NIL | CONS, 0]),
        ("lists", "sort", 1) => (Ret::All(0), [LISTP, 0, 0]),
        ("lists", "splitwith", 2) => (Ret::Split(1), [0, NIL | CONS, 0]),
        ("lists", "subtract", 2) => (Ret::Subtract, [LISTP, LISTP, 0]),
        ("lists", "takewhile", 2) => (Ret::Some(1), [0, NIL | CONS, 0]),
        ("lists", "unzip", 1) => (Ret::Unzip, [LISTP, 0, 0]),
        ("lists", "usort", 1) => (Ret::All(0), [LISTP, 0, 0]),
        ("lists", "zip", 2) => (Ret::Zip, [LISTP, LISTP, 0]),
        ("lists", "zipwith", 3) => (Ret::Mapped, [0, LISTP, LISTP]),
        ("maps", "filter", 2) => (Ret::MapSome(1), [0, ITER, 0]),
        ("maps", "fold", 3) => (Ret::Fold, [0, 0, ITER]),
        ("maps", "map", 2) => (Ret::MapMapped, [0, ITER, 0]),
        ("maps", "update_with", 3) => (Ret::MapAnswer, [0, FUN, MAP]),
        ("maps", "with", 2) => (Ret::MapSome(1), [LISTP, MAP, 0]),
        ("maps", "without", 2) => (Ret::MapSome(1), [LISTP, MAP, 0]),
    }
}

/// Whether OTP registers the MFA as a built-in function.
pub fn is_otp_bif(m: &str, f: &str, a: u32) -> bool {
    let mut lo = 0;
    let mut hi = BIF_COUNT;
    loop {
        if lo >= hi {
            break false;
        }
        let mid = lo + (hi - lo) / 2;
        let c = compare_bif(mid, m, f, a);
        if c < 0 {
            lo = mid + 1;
        } else if c > 0 {
            hi = mid;
        } else {
            break true;
        }
    }
}

/// Direct-BIF fast-path overrides for OTP library wrappers (`erlang.beam`, `maps.beam`,
/// `binary.beam`) that have exact, directly-registered implementations in
/// `abi_names::direct_bif` (and inline machine code in `mach::inline_bif` for `maps:get/3`
/// and `maps:size/1`). Kept sorted bytewise by `(module, function, arity)` for binary search.
/// Note: `lists:reverse/1` is intentionally excluded because OTP raises `function_clause`
/// on non-lists/improper lists whereas `b_reverse1` delegates to `b_reverse2` (`badarg`).
const DIRECT_FAST_BIF_COUNT: usize = 14;

pub const DIRECT_FAST_BIFS: [BifEntry; DIRECT_FAST_BIF_COUNT] = [
    BifEntry { module: "binary", function: "bin_to_list", arity: 1 },
    BifEntry { module: "binary", function: "bin_to_list", arity: 2 },
    BifEntry { module: "binary", function: "bin_to_list", arity: 3 },
    BifEntry { module: "erlang", function: "atom_to_binary", arity: 1 },
    BifEntry { module: "erlang", function: "binary_to_atom", arity: 1 },
    BifEntry { module: "erlang", function: "binary_to_existing_atom", arity: 1 },
    BifEntry { module: "erlang", function: "binary_to_integer", arity: 1 },
    BifEntry { module: "erlang", function: "binary_to_integer", arity: 2 },
    BifEntry { module: "erlang", function: "list_to_integer", arity: 1 },
    BifEntry { module: "erlang", function: "list_to_integer", arity: 2 },
    BifEntry { module: "maps", function: "get", arity: 3 },
    BifEntry { module: "maps", function: "new", arity: 0 },
    BifEntry { module: "maps", function: "size", arity: 1 },
    BifEntry { module: "maps", function: "to_list", arity: 1 },
];

/// Whether the MFA is a verified direct-BIF override that should lower to `CallBif`
/// even when the corresponding OTP wrapper module (`erlang`, `maps`, `binary`)
/// is linked into the closed-world program.
pub fn is_direct_fast_bif(m: &str, f: &str, a: u32) -> bool {
    let mut lo = 0;
    let mut hi = DIRECT_FAST_BIF_COUNT;
    loop {
        if lo >= hi {
            break false;
        }
        let mid = lo + (hi - lo) / 2;
        let c = compare_direct_fast_bif(mid, m, f, a);
        if c < 0 {
            lo = mid + 1;
        } else if c > 0 {
            hi = mid;
        } else {
            break true;
        }
    }
}

/// Whether a call to `m:f/a` resolves to the BIF rather than to a module's export: an OTP BIF
/// (`is_otp_bif`, `BIFS`) or a direct-BIF override of an OTP library wrapper
/// (`is_direct_fast_bif`, `DIRECT_FAST_BIFS`). The one predicate for the BIF-first resolution:
/// `program::resolve_import`, `program::visible_exports` and beamrt's `module_info(exports)`
/// (which lists the rows of these two tables) read it; beamrt registers every name it accepts
/// (`beamrt/tests/bif_registry.rs`).
pub fn resolves_to_bif(m: &str, f: &str, a: u32) -> bool {
    if is_otp_bif(m, f, a) {
        true
    } else {
        is_direct_fast_bif(m, f, a)
    }
}

fn compare_bif_row(entry: BifEntry, module: &str, function: &str, arity: u32) -> i32 {
    let order = cmp_bytes(entry.module.as_bytes(), module.as_bytes());
    if order != 0 {
        return order;
    }
    let order = cmp_bytes(entry.function.as_bytes(), function.as_bytes());
    if order != 0 {
        return order;
    }
    if (entry.arity as u32) < arity {
        -1
    } else if (entry.arity as u32) > arity {
        1
    } else {
        0
    }
}

fn compare_bif(index: usize, module: &str, function: &str, arity: u32) -> i32 {
    compare_bif_row(BIF_ROWS[index], module, function, arity)
}

fn compare_direct_fast_bif(index: usize, module: &str, function: &str, arity: u32) -> i32 {
    compare_bif_row(DIRECT_FAST_BIFS[index], module, function, arity)
}

/// Whether a call to `m:f/a` goes to the runtime's builtin before any export, on both sides: the
/// BIF-first names (`resolves_to_bif`) and the closed-world overrides
/// (`abi_names::is_closed_world_override`, which `program::resolve_import` sends through the
/// runtime resolver). beamrt's resolver looks up the BIF table first exactly for these names
/// (`exports.rs` `lookup_target_miss`); any other registered builtin is reached only when the
/// program has no export of that name (`exports.rs`
/// `registered_builtins_go_first_exactly_when_bif_first`). Placed after every extracted item of
/// this file so the extracted models' source lines do not move.
pub fn bif_first(m: &str, f: &str, a: u32) -> bool {
    resolves_to_bif(m, f, a) || crate::abi_names::is_closed_world_override(m, f, a)
}

/// A program's own export of `m:f/a` that is never a call or spawn target, so the lifter drops it
/// (`program::visible_exports`) and the reference semantics resolves it as outside the program
/// (`LiftSourceNames.bifShadowed` reads this same function): a closed-world override beamrt never
/// resolves to the export (`abi_names::is_override_shadowed`) or a BIF-first name
/// (`resolves_to_bif`).
pub fn export_shadowed(m: &str, f: &str, a: u32) -> bool {
    if crate::abi_names::is_override_shadowed(m, f, a) {
        true
    } else {
        resolves_to_bif(m, f, a)
    }
}

/// `export_shadowed` in build mode `mode`: the certified build (`build_mode::CERTIFIED_BUILD`) also
/// shadows `abi_names::is_certified_shadowed` (`prim_inet:send/2,3`, `code:ensure_loaded/1`),
/// whose export beamrt never enters in a certified image: the builtin is not admitted, so the gate
/// stops it before its `Exc::fallback()` (`R-RT-BIF-GATE`), and the export-first branch of
/// `ensure_loaded` needs a module with a pending `on_load`, which the certified build refuses
/// (`certified_no_on_load`). The certified build with CUT-SWITCH (`build_mode::CUT_SWITCH`) is a
/// certified build too: only its selection check differs. The lifter (`program::visible_exports`)
/// and the reference semantics (`LiftSourceNames.bifShadowed`) read this one function.
pub fn export_shadowed_mode(mode: u64, m: &str, f: &str, a: u32) -> bool {
    if export_shadowed(m, f, a) {
        true
    } else if mode & crate::build_mode::CERTIFIED_BUILD == crate::build_mode::CERTIFIED_BUILD {
        crate::abi_names::is_certified_shadowed(m, f, a)
    } else {
        false
    }
}

/// The runtime resolution of an MFA after any early resolver entries.
#[derive(Clone, Copy)]
#[repr(u8)]
pub enum CallResolution {
    Missing = 0,
    Export(usize),
    Bif(usize),
}

/// The resolver's choice for a name with registered builtin `bif` and program export `export`:
/// the builtin when the name is `bif_first`, else the export, else the builtin as a fallback.
#[inline]
pub fn choose_target(bif: Option<usize>, bif_first: bool, export: Option<usize>) -> CallResolution {
    match (bif, export) {
        (Some(idx), _) if bif_first => CallResolution::Bif(idx),
        (_, Some(code)) => CallResolution::Export(code),
        (Some(idx), None) => CallResolution::Bif(idx),
        (None, None) => CallResolution::Missing,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn direct_fast_bifs_sorted_and_registered() {
        for i in 1..DIRECT_FAST_BIFS.len() {
            let prev = DIRECT_FAST_BIFS[i - 1];
            let cur = DIRECT_FAST_BIFS[i];
            assert!(
                compare_bif_row(prev, cur.module, cur.function, cur.arity as u32) < 0,
                "DIRECT_FAST_BIFS not strictly sorted at index {i}"
            );
        }
        for entry in DIRECT_FAST_BIFS {
            assert!(
                is_direct_fast_bif(entry.module, entry.function, entry.arity as u32),
                "lookup failed for {}:{}/{}",
                entry.module,
                entry.function,
                entry.arity
            );
            assert!(
                crate::abi_names::direct_bif::lookup(
                    entry.module,
                    entry.function,
                    entry.arity as usize,
                )
                .is_some(),
                "DIRECT_FAST_BIFS entry {}:{}/{} missing from direct_bif",
                entry.module,
                entry.function,
                entry.arity
            );
        }
        assert!(!is_direct_fast_bif("lists", "reverse", 1));
        assert!(!is_direct_fast_bif("maps", "get", 2));
        assert!(!is_direct_fast_bif("lists", "sort", 1));
    }

    /// A mode with every bit of `CERTIFIED_BUILD` is the certified build, with or without
    /// `CUT_SWITCH` (the CUT mode is asserted in `lib.rs`'s `cut_switch_is_off_in_the_strict_mode_and_fails_closed`):
    /// a mode with the `CERTIFIED` bit and no `OPT_VERIFY` keeps the certified-only shadows'
    /// exports, as the production build does.
    #[test]
    fn only_the_certified_build_shadows_the_certified_names() {
        use crate::build_mode::{CERTIFIED, CERTIFIED_BUILD};
        for (m, f, a) in [
            ("prim_inet", "send", 2),
            ("prim_inet", "send", 3),
            ("code", "ensure_loaded", 1),
        ] {
            assert!(export_shadowed_mode(CERTIFIED_BUILD, m, f, a), "{m}:{f}/{a}");
            assert!(!export_shadowed_mode(CERTIFIED, m, f, a), "{m}:{f}/{a}");
            assert!(!export_shadowed_mode(0, m, f, a), "{m}:{f}/{a}");
        }
    }
}
