//! What the built-in functions return, and what they took if they returned.
//!
//! The compiler of the language leaves out a test when it knows what a built-in returns
//! (`beam_call_types.erl`), so this table says as much, of the functions `beamrt` implements.
//! A row here is a promise of the runtime, checked against it by
//! `beamrt::scope::hostile::built_ins_return_what_the_compiler_was_promised`.
//!
//! Of a function written in Erlang a row says how its result follows from its arguments, which
//! what is found in its code cannot say for all callers at once. That is only believed if it is
//! proved: with sets nothing is known of in place of the arguments (`arguments`) its code must
//! return no more than the row says. A function that the program does not have either is a
//! built-in of `beamrt` or does not return.

use super::ty::*;
use crate::ssa::bifs::bif_first;
use crate::ssa::SsaProgram;
use alloc::string::String;
use alloc::vec::Vec;

/// What a built-in returns.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Ret {
    /// Any term.
    Any,
    /// Any value of these kinds.
    Kinds(u32),
    /// `true` or `false`.
    Bool,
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
    /// The map that is this argument, or part of it; or with other values. The map of an iterator
    /// if it is one.
    MapSome(u8),
    MapOther(u8),
    /// `lists:keyfind/3`: a tuple with element `N`, or `false`.
    KeyFind,
}

/// What an argument was if the function returned: `0` says nothing, else its kinds; `LISTP`
/// says a proper list, `CONSP` one with an element.
const LISTP: u32 = 1 << 30;
const CONSP: u32 = 1 << 31;
const NUM: u32 = INT | FLOAT;
/// A map or an iterator of one: `{Key, Value, Next}`, `[Path | Map]` or `none`.
const ITER: u32 = MAP | TUPLE | CONS | ATOM;

#[derive(Debug, Clone, Copy)]
pub struct Row {
    pub module: &'static str,
    pub function: &'static str,
    pub arity: u8,
    pub ret: Ret,
    pub args: [u32; 3],
}

const fn row(module: &'static str, function: &'static str, arity: u8, ret: Ret, args: [u32; 3]) -> Row {
    Row { module, function, arity, ret, args }
}

const E: &str = "erlang";
const MATH: &str = "math";

pub const ROWS: &[Row] = &[
    row(E, "map_size", 1, Ret::Kinds(INT), [MAP, 0, 0]),
    row(E, "tuple_size", 1, Ret::Kinds(INT), [TUPLE, 0, 0]),
    row(E, "bit_size", 1, Ret::Kinds(INT), [BITS, 0, 0]),
    row(E, "byte_size", 1, Ret::Kinds(INT), [BITS, 0, 0]),
    row(E, "size", 1, Ret::Kinds(INT), [TUPLE | BITS, 0, 0]),
    row(E, "length", 1, Ret::Kinds(INT), [LISTP, 0, 0]),
    row(E, "hd", 1, Ret::Hd, [CONS, 0, 0]),
    row(E, "tl", 1, Ret::Tl, [CONS, 0, 0]),
    row(E, "not", 1, Ret::Bool, [ATOM, 0, 0]),
    row(E, "and", 2, Ret::Bool, [ATOM, ATOM, 0]),
    row(E, "or", 2, Ret::Bool, [ATOM, ATOM, 0]),
    row(E, "xor", 2, Ret::Bool, [ATOM, ATOM, 0]),
    row(E, "<", 2, Ret::Bool, [0, 0, 0]),
    row(E, "=<", 2, Ret::Bool, [0, 0, 0]),
    row(E, ">", 2, Ret::Bool, [0, 0, 0]),
    row(E, ">=", 2, Ret::Bool, [0, 0, 0]),
    row(E, "==", 2, Ret::Bool, [0, 0, 0]),
    row(E, "/=", 2, Ret::Bool, [0, 0, 0]),
    row(E, "=:=", 2, Ret::Bool, [0, 0, 0]),
    row(E, "=/=", 2, Ret::Bool, [0, 0, 0]),
    row(E, "is_atom", 1, Ret::Bool, [0, 0, 0]),
    row(E, "is_binary", 1, Ret::Bool, [0, 0, 0]),
    row(E, "is_bitstring", 1, Ret::Bool, [0, 0, 0]),
    row(E, "is_boolean", 1, Ret::Bool, [0, 0, 0]),
    row(E, "is_float", 1, Ret::Bool, [0, 0, 0]),
    row(E, "is_function", 1, Ret::Bool, [0, 0, 0]),
    row(E, "is_function", 2, Ret::Bool, [0, INT, 0]),
    row(E, "is_integer", 1, Ret::Bool, [0, 0, 0]),
    row(E, "is_integer", 3, Ret::Bool, [0, INT, INT]),
    row(E, "is_list", 1, Ret::Bool, [0, 0, 0]),
    row(E, "is_map", 1, Ret::Bool, [0, 0, 0]),
    row(E, "is_map_key", 2, Ret::Bool, [0, MAP, 0]),
    row(E, "is_number", 1, Ret::Bool, [0, 0, 0]),
    row(E, "is_pid", 1, Ret::Bool, [0, 0, 0]),
    row(E, "is_port", 1, Ret::Bool, [0, 0, 0]),
    row(E, "is_record", 1, Ret::Bool, [0, 0, 0]),
    row(E, "is_record", 2, Ret::Bool, [0, 0, 0]),
    row(E, "is_record", 3, Ret::Bool, [0, 0, 0]),
    row(E, "is_reference", 1, Ret::Bool, [0, 0, 0]),
    row(E, "is_tuple", 1, Ret::Bool, [0, 0, 0]),
    row(E, "band", 2, Ret::Kinds(INT), [INT, INT, 0]),
    row(E, "bor", 2, Ret::Kinds(INT), [INT, INT, 0]),
    row(E, "bxor", 2, Ret::Kinds(INT), [INT, INT, 0]),
    row(E, "bsl", 2, Ret::Kinds(INT), [INT, INT, 0]),
    row(E, "bsr", 2, Ret::Kinds(INT), [INT, INT, 0]),
    row(E, "bnot", 1, Ret::Kinds(INT), [INT, 0, 0]),
    row(E, "div", 2, Ret::Kinds(INT), [INT, INT, 0]),
    row(E, "rem", 2, Ret::Kinds(INT), [INT, INT, 0]),
    row(E, "float", 1, Ret::Kinds(FLOAT), [NUM, 0, 0]),
    row(E, "round", 1, Ret::Kinds(INT), [NUM, 0, 0]),
    row(E, "floor", 1, Ret::Kinds(INT), [NUM, 0, 0]),
    row(E, "ceil", 1, Ret::Kinds(INT), [NUM, 0, 0]),
    row(E, "trunc", 1, Ret::Kinds(INT), [NUM, 0, 0]),
    row(E, "/", 2, Ret::Kinds(FLOAT), [NUM, NUM, 0]),
    // `+`, `-`, `*`, `abs/1` keep integers and floats apart: `arithmetic`.
    row(E, "+", 2, Ret::Kinds(NUM), [NUM, NUM, 0]),
    row(E, "-", 2, Ret::Kinds(NUM), [NUM, NUM, 0]),
    row(E, "*", 2, Ret::Kinds(NUM), [NUM, NUM, 0]),
    row(E, "+", 1, Ret::Kinds(NUM), [NUM, 0, 0]),
    row(E, "-", 1, Ret::Kinds(NUM), [NUM, 0, 0]),
    row(E, "abs", 1, Ret::Kinds(NUM), [NUM, 0, 0]),
    row(E, "++", 2, Ret::Append, [LISTP, 0, 0]),
    row(E, "--", 2, Ret::Subtract, [LISTP, LISTP, 0]),
    row(E, "min", 2, Ret::Either, [0, 0, 0]),
    row(E, "max", 2, Ret::Either, [0, 0, 0]),
    row(E, "atom_to_list", 1, Ret::List, [ATOM, 0, 0]),
    row(E, "atom_to_binary", 1, Ret::Kinds(BYTES), [ATOM, 0, 0]),
    row(E, "atom_to_binary", 2, Ret::Kinds(BYTES), [ATOM, 0, 0]),
    row(E, "integer_to_list", 1, Ret::Cons, [INT, 0, 0]),
    row(E, "integer_to_list", 2, Ret::Cons, [INT, INT, 0]),
    row(E, "integer_to_binary", 1, Ret::Kinds(BYTES), [INT, 0, 0]),
    row(E, "integer_to_binary", 2, Ret::Kinds(BYTES), [INT, INT, 0]),
    row(E, "binary_to_list", 1, Ret::List, [BITS, 0, 0]),
    row(E, "binary_to_list", 3, Ret::List, [BITS, INT, INT]),
    row(E, "bitstring_to_list", 1, Ret::List, [BITS, 0, 0]),
    row(E, "binary_to_integer", 1, Ret::Kinds(INT), [BITS, 0, 0]),
    row(E, "binary_to_integer", 2, Ret::Kinds(INT), [BITS, INT, 0]),
    row(E, "iolist_to_binary", 1, Ret::Kinds(BYTES), [NIL | CONS | BITS, 0, 0]),
    row(E, "iolist_size", 1, Ret::Kinds(INT), [NIL | CONS | BITS, 0, 0]),
    row(E, "list_to_binary", 1, Ret::Kinds(BYTES), [NIL | CONS, 0, 0]),
    row(E, "list_to_bitstring", 1, Ret::Kinds(BITS), [NIL | CONS, 0, 0]),
    row(E, "list_to_integer", 1, Ret::Kinds(INT), [CONSP, 0, 0]),
    row(E, "list_to_integer", 2, Ret::Kinds(INT), [CONSP, INT, 0]),
    row(E, "list_to_atom", 1, Ret::Kinds(ATOM), [NIL | CONS, 0, 0]),
    row(E, "list_to_tuple", 1, Ret::ListToTuple, [LISTP, 0, 0]),
    row(E, "tuple_to_list", 1, Ret::TupleToList, [TUPLE, 0, 0]),
    row(E, "term_to_binary", 1, Ret::Kinds(BYTES), [0, 0, 0]),
    row(E, "term_to_binary", 2, Ret::Kinds(BYTES), [0, 0, 0]),
    row(E, "element", 2, Ret::Element, [INT, TUPLE, 0]),
    row(E, "setelement", 3, Ret::SetElement, [INT, TUPLE, 0]),
    row(E, "map_get", 2, Ret::MapValue, [0, MAP, 0]),
    row(E, "binary_part", 2, Ret::Kinds(BYTES), [BITS, TUPLE, 0]),
    row(E, "binary_part", 3, Ret::Kinds(BYTES), [BITS, INT, INT]),
    row(E, "split_binary", 2, Ret::Pair(BITS, BITS), [BITS, INT, 0]),
    row(E, "make_ref", 0, Ret::Kinds(REF), [0, 0, 0]),
    row(E, "alias", 0, Ret::Kinds(REF), [0, 0, 0]),
    row(E, "alias", 1, Ret::Kinds(REF), [LISTP, 0, 0]),
    row(E, "monitor", 2, Ret::Kinds(REF), [0, 0, 0]),
    row(E, "monitor", 3, Ret::Kinds(REF), [0, 0, LISTP]),
    row(E, "spawn", 1, Ret::Kinds(PID), [FUN, 0, 0]),
    row(E, "spawn", 2, Ret::Kinds(PID), [ATOM, FUN, 0]),
    row(E, "spawn", 3, Ret::Kinds(PID), [ATOM, ATOM, LISTP]),
    row(E, "spawn_link", 1, Ret::Kinds(PID), [FUN, 0, 0]),
    row(E, "spawn_link", 2, Ret::Kinds(PID), [ATOM, FUN, 0]),
    row(E, "spawn_link", 3, Ret::Kinds(PID), [ATOM, ATOM, LISTP]),
    row(E, "spawn_monitor", 1, Ret::Pair(PID, REF), [FUN, 0, 0]),
    row(E, "spawn_monitor", 2, Ret::Pair(PID, REF), [ATOM, FUN, 0]),
    row(E, "spawn_monitor", 3, Ret::Pair(PID, REF), [ATOM, ATOM, LISTP]),
    row(E, "spawn_opt", 4, Ret::SpawnOpt, [ATOM, ATOM, LISTP]),
    row(E, "spawn_request", 1, Ret::Kinds(REF), [0, 0, 0]),
    row(E, "spawn_request", 2, Ret::Kinds(REF), [0, 0, 0]),
    row(E, "spawn_request", 3, Ret::Kinds(REF), [0, 0, 0]),
    row(E, "spawn_request", 4, Ret::Kinds(REF), [0, 0, 0]),
    row(E, "spawn_request", 5, Ret::Kinds(REF), [0, 0, 0]),
    row(E, "self", 0, Ret::Kinds(PID), [0, 0, 0]),
    row(E, "node", 0, Ret::Kinds(ATOM), [0, 0, 0]),
    row(E, "node", 1, Ret::Kinds(ATOM), [PID | PORT | REF, 0, 0]),
    row(E, "convert_time_unit", 3, Ret::Kinds(INT), [0, 0, 0]),
    row(E, "monotonic_time", 0, Ret::Kinds(INT), [0, 0, 0]),
    row(E, "phash2", 1, Ret::Kinds(INT), [0, 0, 0]),
    row(E, "phash2", 2, Ret::Kinds(INT), [0, 0, 0]),
    row(E, "unique_integer", 0, Ret::Kinds(INT), [0, 0, 0]),
    row(E, "unique_integer", 1, Ret::Kinds(INT), [0, 0, 0]),
    row(E, "make_fun", 3, Ret::Kinds(FUN), [ATOM, ATOM, INT]),
    row(E, "error", 1, Ret::Never, [0, 0, 0]),
    row(E, "error", 2, Ret::Never, [0, 0, 0]),
    row(E, "error", 3, Ret::Never, [0, 0, 0]),
    row(E, "raise", 3, Ret::Raise, [0, 0, 0]),
    row(E, "exit", 1, Ret::Never, [0, 0, 0]),
    row(E, "throw", 1, Ret::Never, [0, 0, 0]),
    row(MATH, "acos", 1, Ret::Kinds(FLOAT), [NUM, 0, 0]),
    row(MATH, "acosh", 1, Ret::Kinds(FLOAT), [NUM, 0, 0]),
    row(MATH, "asin", 1, Ret::Kinds(FLOAT), [NUM, 0, 0]),
    row(MATH, "asinh", 1, Ret::Kinds(FLOAT), [NUM, 0, 0]),
    row(MATH, "atan", 1, Ret::Kinds(FLOAT), [NUM, 0, 0]),
    row(MATH, "atan2", 2, Ret::Kinds(FLOAT), [NUM, NUM, 0]),
    row(MATH, "atanh", 1, Ret::Kinds(FLOAT), [NUM, 0, 0]),
    row(MATH, "ceil", 1, Ret::Kinds(FLOAT), [NUM, 0, 0]),
    row(MATH, "cos", 1, Ret::Kinds(FLOAT), [NUM, 0, 0]),
    row(MATH, "cosh", 1, Ret::Kinds(FLOAT), [NUM, 0, 0]),
    row(MATH, "erf", 1, Ret::Kinds(FLOAT), [NUM, 0, 0]),
    row(MATH, "erfc", 1, Ret::Kinds(FLOAT), [NUM, 0, 0]),
    row(MATH, "exp", 1, Ret::Kinds(FLOAT), [NUM, 0, 0]),
    row(MATH, "floor", 1, Ret::Kinds(FLOAT), [NUM, 0, 0]),
    row(MATH, "fmod", 2, Ret::Kinds(FLOAT), [NUM, NUM, 0]),
    row(MATH, "log", 1, Ret::Kinds(FLOAT), [NUM, 0, 0]),
    row(MATH, "log10", 1, Ret::Kinds(FLOAT), [NUM, 0, 0]),
    row(MATH, "log2", 1, Ret::Kinds(FLOAT), [NUM, 0, 0]),
    row(MATH, "pow", 2, Ret::Kinds(FLOAT), [NUM, NUM, 0]),
    row(MATH, "sin", 1, Ret::Kinds(FLOAT), [NUM, 0, 0]),
    row(MATH, "sinh", 1, Ret::Kinds(FLOAT), [NUM, 0, 0]),
    row(MATH, "sqrt", 1, Ret::Kinds(FLOAT), [NUM, 0, 0]),
    row(MATH, "tan", 1, Ret::Kinds(FLOAT), [NUM, 0, 0]),
    row(MATH, "tanh", 1, Ret::Kinds(FLOAT), [NUM, 0, 0]),
    row("lists", "keyfind", 3, Ret::KeyFind, [0, INT, NIL | CONS]),
    row("lists", "keymember", 3, Ret::Bool, [0, INT, NIL | CONS]),
    row("lists", "member", 2, Ret::Bool, [0, NIL | CONS, 0]),
    row("lists", "reverse", 2, Ret::Reverse, [LISTP, 0, 0]),
    row("maps", "find", 2, Ret::MapFind, [0, MAP, 0]),
    row("maps", "from_keys", 2, Ret::MapFromKeys, [LISTP, 0, 0]),
    row("maps", "from_list", 1, Ret::MapFromList, [LISTP, 0, 0]),
    row("maps", "get", 2, Ret::MapValue, [0, MAP, 0]),
    row("maps", "get", 3, Ret::MapValueOr, [0, MAP, 0]),
    row("maps", "is_key", 2, Ret::Bool, [0, MAP, 0]),
    row("maps", "keys", 1, Ret::MapKeys, [MAP, 0, 0]),
    row("maps", "merge", 2, Ret::MapMerge, [MAP, MAP, 0]),
    row("maps", "new", 0, Ret::MapNew, [0, 0, 0]),
    row("maps", "put", 3, Ret::MapPut, [0, 0, MAP]),
    row("maps", "remove", 2, Ret::MapRemove, [0, MAP, 0]),
    row("maps", "size", 1, Ret::Kinds(INT), [MAP, 0, 0]),
    row("maps", "take", 2, Ret::MapTake, [0, MAP, 0]),
    row("maps", "to_list", 1, Ret::MapToList, [ITER, 0, 0]),
    row("maps", "update", 3, Ret::MapUpdate, [0, 0, MAP]),
    row("maps", "values", 1, Ret::MapValues, [MAP, 0, 0]),
    row("lists", "append", 1, Ret::Any, [LISTP, 0, 0]),
    row("lists", "append", 2, Ret::Append, [LISTP, 0, 0]),
    row("lists", "subtract", 2, Ret::Subtract, [LISTP, LISTP, 0]),
    row("lists", "all", 2, Ret::Bool, [0, NIL | CONS, 0]),
    row("lists", "any", 2, Ret::Bool, [0, NIL | CONS, 0]),
    row("lists", "prefix", 2, Ret::Bool, [NIL | CONS, NIL | CONS, 0]),
    row("lists", "suffix", 2, Ret::Bool, [NIL | CONS, NIL | CONS, 0]),
    row("lists", "foldl", 3, Ret::Fold, [0, 0, LISTP]),
    row("lists", "foldr", 3, Ret::Fold, [0, 0, LISTP]),
    row("lists", "droplast", 1, Ret::Some(0), [LISTP, 0, 0]),
    row("lists", "dropwhile", 2, Ret::Rest(1), [0, NIL | CONS, 0]),
    row("lists", "duplicate", 2, Ret::Repeat, [INT, 0, 0]),
    row("lists", "filter", 2, Ret::Some(1), [0, LISTP, 0]),
    row("lists", "flatten", 1, Ret::List, [LISTP, 0, 0]),
    row("lists", "map", 2, Ret::Mapped, [0, LISTP, 0]),
    row("lists", "reverse", 1, Ret::All(0), [LISTP, 0, 0]),
    row("lists", "sort", 1, Ret::All(0), [LISTP, 0, 0]),
    row("lists", "takewhile", 2, Ret::Some(1), [0, NIL | CONS, 0]),
    row("lists", "unzip", 1, Ret::Unzip, [LISTP, 0, 0]),
    row("lists", "usort", 1, Ret::All(0), [LISTP, 0, 0]),
    row("lists", "zip", 2, Ret::Zip, [LISTP, LISTP, 0]),
    row("lists", "zipwith", 3, Ret::Mapped, [0, LISTP, LISTP]),
    row("lists", "mapfoldl", 3, Ret::MapFold, [0, 0, LISTP]),
    row("lists", "mapfoldr", 3, Ret::MapFold, [0, 0, LISTP]),
    row("lists", "partition", 2, Ret::Partition(1), [0, LISTP, 0]),
    row("lists", "search", 2, Ret::Search(1), [0, NIL | CONS, 0]),
    row("lists", "splitwith", 2, Ret::Split(1), [0, NIL | CONS, 0]),
    row("maps", "filter", 2, Ret::MapSome(1), [0, ITER, 0]),
    row("maps", "map", 2, Ret::MapOther(1), [0, ITER, 0]),
    row("maps", "fold", 3, Ret::Fold, [0, 0, ITER]),
    row("maps", "update_with", 3, Ret::MapAnswer, [0, FUN, MAP]),
    row("maps", "with", 2, Ret::MapSome(1), [LISTP, MAP, 0]),
    row("maps", "without", 2, Ret::MapSome(1), [LISTP, MAP, 0]),
];

/// The rows by the atoms of one program: `(module atom, function atom, arity, row)`, ascending.
#[derive(Debug, Clone, Default)]
pub struct Bifs {
    rows: Vec<(u32, u32, u32, u32)>,
    /// The function of the program that is meant by each of `ROWS`, or `u32::MAX` if a call of that
    /// name is one of `beamrt`'s built-in.
    pub functions: Vec<u32>,
    /// The atom `monitor`, or `u32::MAX`.
    monitor: u32,
}

fn atom_named(sorted: &[u32], atoms: &[String], name: &str) -> Option<u32> {
    let mut lo = 0;
    let mut hi = sorted.len();
    while lo < hi {
        let mid = lo + (hi - lo) / 2;
        if atoms[sorted[mid] as usize].as_str() < name {
            lo = mid + 1;
        } else {
            hi = mid;
        }
    }
    if lo < sorted.len() && atoms[sorted[lo] as usize].as_str() == name {
        Some(sorted[lo])
    } else {
        None
    }
}

/// The atoms by name: a bottom-up merge sort.
fn by_name(atoms: &[String]) -> Vec<u32> {
    let n = atoms.len();
    let mut from: Vec<u32> = Vec::with_capacity(n);
    let mut k = 0;
    while k < n {
        from.push(k as u32);
        k += 1;
    }
    let mut run = 1;
    while run < n {
        let mut to: Vec<u32> = Vec::with_capacity(n);
        let mut lo = 0;
        while lo < n {
            merge(&from, lo, run, atoms, &mut to);
            lo += 2 * run;
        }
        from = to;
        run *= 2;
    }
    from
}

/// Append the merge of the runs of `run` atoms at `lo` and after it to `to`.
fn merge(from: &[u32], lo: usize, run: usize, atoms: &[String], to: &mut Vec<u32>) {
    let mid = if lo + run < from.len() { lo + run } else { from.len() };
    let hi = if mid + run < from.len() { mid + run } else { from.len() };
    let (mut a, mut b) = (lo, mid);
    while a < mid || b < hi {
        let left = b >= hi || (a < mid && atoms[from[a] as usize] <= atoms[from[b] as usize]);
        if left {
            to.push(from[a]);
            a += 1;
        } else {
            to.push(from[b]);
            b += 1;
        }
    }
}

impl Bifs {
    pub fn new(ssa: &SsaProgram) -> Bifs {
        let atoms = &ssa.atom_table;
        let sorted = by_name(atoms);
        let mut rows = Vec::with_capacity(ROWS.len());
        let mut k = 0;
        while k < ROWS.len() {
            let r = &ROWS[k];
            if let (Some(m), Some(f)) = (atom_named(&sorted, atoms, r.module), atom_named(&sorted, atoms, r.function)) {
                rows.push((m, f, r.arity as u32, k as u32));
            }
            k += 1;
        }
        rows.sort_unstable();
        let monitor = match atom_named(&sorted, atoms, "monitor") {
            Some(a) => a,
            None => u32::MAX,
        };
        let mut b = Bifs { rows, functions: Vec::new(), monitor };
        b.functions.resize(ROWS.len(), u32::MAX);
        k = 0;
        while k < ssa.exports.len() {
            let (m, f, arity, id) = ssa.exports[k];
            if let Some(r) = b.index(m, f, arity as usize) {
                // As the call is resolved: the module of these has no more than a stub of them.
                if !bif_first(ROWS[r].module, ROWS[r].function, arity) {
                    b.functions[r] = id.0;
                }
            }
            k += 1;
        }
        b
    }

    /// Whether options of type `t` ask for a monitor, and for nothing else.
    pub fn monitors(&self, t: &mut Types, options: Ty) -> bool {
        let monitor = t.atom(self.monitor);
        let n = t.get(options);
        n.bits == CONS && n.elem == monitor
    }

    /// Which of `ROWS` tells of a call of this name: none if it is one of a function the program has.
    pub fn built_in(&self, module: u32, function: u32, arity: usize) -> Option<usize> {
        match self.index(module, function, arity) {
            Some(r) if self.functions[r] == u32::MAX => Some(r),
            _ => None,
        }
    }

    /// Which of `ROWS` is of this name.
    fn index(&self, module: u32, function: u32, arity: usize) -> Option<usize> {
        let key = (module, function, arity as u32, 0);
        let mut lo = 0;
        let mut hi = self.rows.len();
        while lo < hi {
            let mid = lo + (hi - lo) / 2;
            if self.rows[mid] < key {
                lo = mid + 1;
            } else {
                hi = mid;
            }
        }
        if lo < self.rows.len() && (self.rows[lo].0, self.rows[lo].1, self.rows[lo].2) == (module, function, arity as u32) {
            Some(self.rows[lo].3 as usize)
        } else {
            None
        }
    }
}

/// What argument `k` of `r` was if the function returned.
pub fn taken(t: &mut Types, r: &Row, k: usize) -> Ty {
    let a = if k < 3 { r.args[k] } else { 0 };
    if a == 0 {
        ANY
    } else if a == LISTP {
        t.list(ANY)
    } else if a == CONSP {
        let nil = t.kinds(NIL);
        t.cons(ANY, nil)
    } else {
        t.kinds(a)
    }
}

fn boolean(t: &mut Types) -> Ty {
    t.atoms(crate::abi::ATOM_TRUE, crate::abi::ATOM_FALSE)
}

/// The elements of a list that is all there.
fn elements(t: &mut Types, l: Ty) -> Ty {
    let nil = t.kinds(NIL);
    let c = t.cons(ANY, nil);
    let c = t.meet(l, c);
    t.get(c).elem
}

/// The proper list `l` may be, ending in `end` instead of `[]`.
fn ended(t: &mut Types, l: Ty, end: Ty) -> Ty {
    let bits = t.bits(l);
    let elem = elements(t, l);
    let mut out = if bits & NIL != 0 { end } else { NONE };
    if elem != NONE {
        // A list in front of a list is one list.
        let c = {
            let n = t.get(end).clone();
            let e = t.join(elem, n.elem);
            let only_end = if end == ANY {
                ANY
            } else {
                let cells = t.kinds(CONS);
                let rest = t.without(end, cells);
                t.join(rest, n.term)
            };
            t.cons(e, only_end)
        };
        out = t.join(out, c);
    }
    out
}

/// Integers stay integers, and a float makes a float.
pub fn arithmetic(t: &mut Types, args: &[Ty]) -> Ty {
    let mut all_int = true;
    let mut a_float = false;
    let mut k = 0;
    while k < args.len() {
        let b = t.bits(args[k]) & NUM;
        all_int &= b == INT;
        a_float |= b == FLOAT;
        k += 1;
    }
    if all_int {
        return t.kinds(INT);
    }
    t.kinds(if a_float {
        FLOAT
    } else {
        NUM
    })
}

/// The sum of two integers of these types (`minus`: the difference).
pub fn sum(t: &mut Types, a: Ty, b: Ty, minus: bool) -> Ty {
    let args = [a, b];
    let (a, b) = (t.get(a).clone(), t.get(b).clone());
    if a.bits != INT || b.bits != INT {
        return arithmetic(t, &args);
    }
    let (lo, hi) = if minus { (negative(b.hi), negative(b.lo)) } else { (b.lo, b.hi) };
    let (lo, hi) = (plus(a.lo, lo), plus(a.hi, hi));
    // What counts has no bound: there would be no end to finding it.
    t.ints(if lo < -MAX_COUNT { LEAST } else { lo }, if hi > MAX_COUNT { MOST } else { hi })
}

const MAX_COUNT: i32 = 8;

fn negative(x: i32) -> i32 {
    if x == LEAST {
        MOST
    } else if x == MOST {
        LEAST
    } else {
        -x
    }
}

/// The sum of two bounds on the same side: none if either is none.
fn plus(a: i32, b: i32) -> i32 {
    if a == LEAST || a == MOST {
        a
    } else if b == LEAST || b == MOST {
        b
    } else {
        a.saturating_add(b)
    }
}

/// What `r` returns for arguments of the types `args`, which are already met with `taken`.
/// `index` is the value of argument 0 or 1 where it is a constant tuple index, and of
/// `spawn_opt/4` whether the only option is `monitor`.
pub fn returned(t: &mut Types, r: &Row, args: &[Ty], index: Option<u32>) -> Ty {
    let mut k = 0;
    while k < args.len() {
        if args[k] == NONE {
            return NONE;
        }
        k += 1;
    }
    match r.ret {
        Ret::Any => ANY,
        Ret::Kinds(NUM) => arithmetic(t, args),
        Ret::Kinds(b) => t.kinds(b),
        Ret::Bool => boolean(t),
        Ret::Never => NONE,
        Ret::Raise => {
            let class = t.atoms(crate::abi::ATOM_ERROR, crate::abi::ATOM_EXIT);
            let throw = t.atom(crate::abi::ATOM_THROW);
            let class = t.join(class, throw);
            if t.leq(args[0], class) && t.bits(args[2]) == NIL {
                NONE
            } else {
                t.atom(crate::abi::ATOM_BADARG)
            }
        }
        Ret::List => t.list(ANY),
        Ret::Cons => {
            let nil = t.kinds(NIL);
            t.cons(ANY, nil)
        }
        Ret::Pair(a, b) => {
            let a = t.kinds(a);
            let b = t.kinds(b);
            t.tuple(alloc::vec![a, b])
        }
        Ret::SpawnOpt => {
            let pid = t.kinds(PID);
            let reference = t.kinds(REF);
            let pair = t.tuple(alloc::vec![pid, reference]);
            if index == Some(1) {
                pair
            } else {
                t.join(pid, pair)
            }
        }
        Ret::Hd => t.get(args[0]).elem,
        Ret::Tl => t.tail(args[0]),
        Ret::Element => match index {
            Some(i) if i > 0 => {
                let want = t.tuple_of_size(i, false);
                let tuple = t.meet(args[1], want);
                match t.element(tuple, i - 1) {
                    Some(e) => e,
                    None => ANY,
                }
            }
            _ => t.some_element(args[1]),
        },
        Ret::SetElement => match index {
            Some(i) if i > 0 => {
                let want = t.tuple_of_size(i, false);
                let tuple = t.meet(args[1], want);
                t.set_element(tuple, i - 1, args[2])
            }
            _ => t.sizes(args[1]),
        },
        Ret::TupleToList => {
            let one = t.tuple_of_size(1, false);
            if t.leq(args[0], one) {
                let nil = t.kinds(NIL);
                t.cons(ANY, nil)
            } else {
                t.list(ANY)
            }
        }
        Ret::ListToTuple => {
            let n = if t.bits(args[0]) & NIL == 0 { 1 } else { 0 };
            t.tuple_of_size(n, false)
        }
        Ret::Append | Ret::Reverse => ended(t, args[0], args[1]),
        Ret::Subtract => {
            let e = elements(t, args[0]);
            t.list(e)
        }
        Ret::Either => t.join(args[0], args[1]),
        Ret::MapValue => t.get(args[1]).val,
        Ret::MapValueOr => {
            let v = t.get(args[1]).val;
            t.join(v, args[2])
        }
        Ret::MapFind => {
            let v = t.get(args[1]).val;
            let error = t.atom(crate::abi::ATOM_ERROR);
            if v == NONE {
                return error;
            }
            let ok = t.atom(crate::abi::ATOM_OK);
            let found = t.tuple(alloc::vec![ok, v]);
            t.join(found, error)
        }
        Ret::MapTake => {
            let v = t.get(args[1]).val;
            let error = t.atom(crate::abi::ATOM_ERROR);
            if v == NONE {
                return error;
            }
            let found = t.tuple(alloc::vec![v, args[1]]);
            t.join(found, error)
        }
        Ret::MapKeys => {
            let k = t.get(args[0]).key;
            t.list(k)
        }
        Ret::MapValues => {
            let v = t.get(args[0]).val;
            t.list(v)
        }
        Ret::MapToList if t.bits(args[0]) != MAP => {
            let pair = t.tuple(alloc::vec![ANY, ANY]);
            t.list(pair)
        }
        Ret::MapToList => {
            let (k, v) = (t.get(args[0]).key, t.get(args[0]).val);
            if k == NONE || v == NONE {
                return t.kinds(NIL);
            }
            let pair = t.tuple(alloc::vec![k, v]);
            t.list(pair)
        }
        Ret::MapNew => t.map(NONE, NONE),
        Ret::MapPut | Ret::MapUpdate => put_pair(t, args[2], args[0], args[1]),
        Ret::MapMerge => {
            let (k, v) = (t.get(args[1]).key, t.get(args[1]).val);
            put_pair(t, args[0], k, v)
        }
        Ret::MapRemove => args[1],
        Ret::MapFromKeys => {
            let k = elements(t, args[0]);
            t.map(k, if k == NONE { NONE } else { args[1] })
        }
        Ret::MapFromList => {
            let e = elements(t, args[0]);
            if e == NONE {
                return t.map(NONE, NONE);
            }
            let pair = t.tuple_of_size(2, true);
            let pair = t.meet(e, pair);
            match (t.element(pair, 0), t.element(pair, 1)) {
                (Some(k), Some(v)) => t.map(k, v),
                _ => t.kinds(MAP),
            }
        }
        Ret::Some(a) => some_of(t, args[a as usize]),
        Ret::All(a) => {
            let e = t.in_list(args[a as usize]);
            if t.bits(args[a as usize]) == CONS {
                let nil = t.kinds(NIL);
                t.cons(e, nil)
            } else {
                some_of(t, args[a as usize])
            }
        }
        Ret::Rest(a) => rest_of(t, args[a as usize]),
        Ret::Partition(a) => {
            let l = some_of(t, args[a as usize]);
            t.tuple(alloc::vec![l, l])
        }
        Ret::Split(a) => {
            let l = some_of(t, args[a as usize]);
            let r = rest_of(t, args[a as usize]);
            t.tuple(alloc::vec![l, r])
        }
        Ret::Search(a) => {
            let no = t.atom(crate::abi::ATOM_FALSE);
            let e = t.in_list(args[a as usize]);
            if e == NONE {
                return no;
            }
            let found = t.tuple(alloc::vec![ANY, e]);
            t.join(found, no)
        }
        Ret::Repeat => t.list(args[1]),
        Ret::Zip => {
            let (a, b) = (t.in_list(args[0]), t.in_list(args[1]));
            if a == NONE || b == NONE {
                return t.kinds(NIL);
            }
            let pair = t.tuple(alloc::vec![a, b]);
            t.list(pair)
        }
        Ret::Unzip => {
            let pair = t.tuple_of_size(2, true);
            let e = t.in_list(args[0]);
            let pair = t.meet(e, pair);
            let (a, b) = match (t.element(pair, 0), t.element(pair, 1)) {
                (Some(a), Some(b)) => (a, b),
                _ => (ANY, ANY),
            };
            let (a, b) = (t.list(a), t.list(b));
            t.tuple(alloc::vec![a, b])
        }
        Ret::Mapped => {
            if t.in_list(args[1]) == NONE {
                return t.kinds(NIL);
            }
            let e = answer(t, args[0]);
            if t.bits(args[1]) == CONS {
                let nil = t.kinds(NIL);
                t.cons(e, nil)
            } else {
                t.list(e)
            }
        }
        Ret::Fold => {
            let last = answer(t, args[0]);
            if t.bits(args[2]) == CONS && r.args[2] == LISTP {
                last
            } else {
                t.join(args[1], last)
            }
        }
        Ret::MapFold => {
            let e = answer(t, args[0]);
            let pair = t.tuple_of_size(2, true);
            let pair = t.meet(e, pair);
            let (e, last) = match (t.element(pair, 0), t.element(pair, 1)) {
                (Some(e), Some(last)) => (e, last),
                _ => (ANY, ANY),
            };
            let l = if t.bits(args[2]) == CONS {
                let nil = t.kinds(NIL);
                t.cons(e, nil)
            } else {
                t.list(e)
            };
            let last = if t.bits(args[2]) == CONS { last } else { t.join(args[1], last) };
            t.tuple(alloc::vec![l, last])
        }
        Ret::MapAnswer => {
            let (k, v) = (t.get(args[2]).key, t.get(args[2]).val);
            let new = answer(t, args[1]);
            let v = t.join(v, new);
            t.map(k, if k == NONE { NONE } else { v })
        }
        Ret::MapSome(a) | Ret::MapOther(a) if t.bits(args[a as usize]) != MAP => t.kinds(MAP),
        Ret::MapSome(a) => {
            let (k, v) = (t.get(args[a as usize]).key, t.get(args[a as usize]).val);
            t.map(k, v)
        }
        Ret::MapOther(a) => {
            let k = t.get(args[a as usize]).key;
            t.map(k, if k == NONE { NONE } else { ANY })
        }
        Ret::KeyFind => {
            let no = t.atom(crate::abi::ATOM_FALSE);
            // The end of the list may not have been looked at.
            let e = t.in_list(args[2]);
            let want = t.tuple_of_size(index.unwrap_or(0), false);
            let mut found = t.meet(e, want);
            if let Some(i) = index {
                if i > 0 {
                    let key = t.equal_to(args[0]);
                    found = t.with_element(found, i - 1, key);
                }
            }
            t.join(found, no)
        }
    }
}

/// What a fun of type `f` returns, if `f` is one.
fn answer(t: &Types, f: Ty) -> Ty {
    t.get(f).ret
}

fn some_of(t: &mut Types, l: Ty) -> Ty {
    let e = t.in_list(l);
    if e == NONE {
        t.kinds(NIL)
    } else {
        t.list(e)
    }
}

fn rest_of(t: &mut Types, l: Ty) -> Ty {
    let nil = t.kinds(NIL);
    let cells = t.kinds(CONS);
    let cells = t.meet(l, cells);
    if cells == NONE {
        return nil;
    }
    t.join(nil, cells)
}

/// The arguments of round `k` of a row, for the sets `e` and `e2`: every one is any term, but what
/// the row reads of it is of these sets. `None` after the last round, and at once if the row
/// cannot be proved so.
///
/// A row is proved if its function returns what `returned` says in every round for sets nothing is
/// known of (`Types::variable`). Then the same is true with any others in their place, so of
/// arguments that are within a round (`promised`).
pub fn arguments(t: &mut Types, r: &Row, k: u32, e: Ty, e2: Ty) -> Option<Vec<Ty>> {
    let mut args = Vec::new();
    args.resize(r.arity as usize, ANY);
    match r.ret {
        Ret::Rest(a) | Ret::Split(a) if k == 0 => args[a as usize] = t.list_ending(e, e2),
        Ret::Unzip if k == 0 => {
            let pair = t.tuple(alloc::vec![e, e2]);
            let pair = t.any_but_pair(pair);
            args[0] = t.any_list_of(pair);
        }
        Ret::Some(a) | Ret::Partition(a) | Ret::Search(a) if k == 0 => {
            args[a as usize] = t.any_list_of(e);
        }
        Ret::All(a) if k <= 1 => {
            let l = t.any_list_of(e);
            let cells = t.kinds(CONS);
            args[a as usize] = if k == 0 { l } else { t.meet(l, cells) };
        }
        Ret::Repeat if k == 0 => args[1] = e,
        Ret::Zip if k == 0 => {
            args[0] = t.any_list_of(e);
            args[1] = t.any_list_of(e2);
        }
        Ret::Mapped if k <= 2 => {
            args[0] = t.any_fun_of(e);
            if k == 1 {
                args[1] = t.kinds(CONS);
            }
            if k == 2 {
                args[1] = t.kinds(ANY_BITS & !CONS);
            }
        }
        Ret::Fold if k == 0 || k == 1 && r.args[2] == LISTP => {
            args[0] = t.any_fun_of(e);
            if k == 0 {
                args[1] = e;
            } else {
                args[2] = t.kinds(CONS);
            }
        }
        Ret::MapFold if k <= 1 => {
            let pair = t.tuple(alloc::vec![e, e2]);
            let pair = t.any_but_pair(pair);
            args[0] = t.any_fun_of(pair);
            if k == 0 {
                args[1] = e2;
            } else {
                args[2] = t.kinds(CONS);
            }
        }
        Ret::MapAnswer if k == 0 => {
            args[1] = t.any_fun_of(e);
            args[2] = t.map(e2, e);
        }
        Ret::Append if k <= 1 => {
            let l = t.any_list_of(e);
            let cells = t.kinds(CONS);
            args[0] = if k == 0 { l } else { t.meet(l, cells) };
            args[1] = t.list_ending(e, e2);
        }
        Ret::MapSome(a) if k == 0 => args[a as usize] = t.map(e, e2),
        Ret::Subtract if k == 0 => args[0] = t.any_list_of(e),
        _ => return None,
    }
    Some(args)
}

/// Sets that `args` are most likely within round `k` of `r` for: whether they are is another
/// question.
fn sets(t: &mut Types, r: &Row, k: u32, args: &[Ty]) -> (Ty, Ty) {
    match r.ret {
        Ret::Rest(a) | Ret::Split(a) => ending(t, args[a as usize]),
        Ret::Unzip => {
            let e = t.in_list(args[0]);
            pair_of(t, e)
        }
        Ret::Some(a) | Ret::Partition(a) | Ret::Search(a) | Ret::All(a) => (t.in_list(args[a as usize]), NONE),
        Ret::Subtract => (t.in_list(args[0]), NONE),
        Ret::Repeat => (args[1], NONE),
        Ret::Zip => (t.in_list(args[0]), t.in_list(args[1])),
        Ret::Mapped => (answer(t, args[0]), NONE),
        Ret::Fold => {
            let last = answer(t, args[0]);
            (if k == 0 { t.join(args[1], last) } else { last }, NONE)
        }
        Ret::MapFold => {
            let both = answer(t, args[0]);
            let (e, last) = pair_of(t, both);
            (e, if k == 0 { t.join(args[1], last) } else { last })
        }
        Ret::MapAnswer => {
            let (key, val) = (t.get(args[2]).key, t.get(args[2]).val);
            let new = answer(t, args[1]);
            (t.join(val, new), key)
        }
        Ret::Append => {
            let (e, end) = ending(t, args[1]);
            let first = t.in_list(args[0]);
            (t.join(first, e), end)
        }
        Ret::MapSome(a) => (t.get(args[a as usize]).key, t.get(args[a as usize]).val),
        _ => (NONE, NONE),
    }
}

/// The elements of a list `l`, and what `l` is or ends in.
fn ending(t: &mut Types, l: Ty) -> (Ty, Ty) {
    let (elem, end) = (t.get(l).elem, t.get(l).term);
    let cells = t.kinds(CONS);
    let other = t.without(l, cells);
    (elem, t.join(other, end))
}

/// The elements of the pairs in `e`.
fn pair_of(t: &mut Types, e: Ty) -> (Ty, Ty) {
    let pair = t.tuple_of_size(2, true);
    let pair = t.meet(e, pair);
    match (t.element(pair, 0), t.element(pair, 1)) {
        (Some(a), Some(b)) => (a, b),
        _ => (ANY, ANY),
    }
}

/// What a function that `r` is proved of returns for `args`: what all rounds say that these are
/// within.
pub fn promised(t: &mut Types, r: &Row, args: &[Ty]) -> Ty {
    let mut says = ANY;
    let mut k = 0;
    let mut more = true;
    while more {
        let (e, e2) = sets(t, r, k, args);
        match arguments(t, r, k, e, e2) {
            None => more = false,
            Some(round) => {
                if t.leq_all(args, &round) {
                    let one = returned(t, r, &round, None);
                    says = t.meet(says, one);
                }
                k += 1;
            }
        }
    }
    says
}

/// The map `m` with a `key` that may be new and a `val`.
pub fn put_pair(t: &mut Types, m: Ty, key: Ty, val: Ty) -> Ty {
    let (k, v) = (t.get(m).key, t.get(m).val);
    let k = t.join(k, key);
    let v = t.join(v, val);
    t.map(k, v)
}
