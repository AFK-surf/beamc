//! Static register-call identifiers shared by the compiler and runtime.
//!
//! Adding an entry opts a registered BIF into the direct call ABI. It must
//! neither run synchronous GC with its arguments still in use nor participate
//! in export resolution or the OTP startup lifecycle. A trap is allowed.
//! IDs are part of the object ABI. Keep the list append-only.
const MODULE_BITS: u32 = 20;
pub const MODULE_LIMIT: u32 = 1 << MODULE_BITS;
pub const MAX_ARITY: usize = 3;
/// One registry row (`MFA_ROWS`): module, function and arity of a direct BIF.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) struct MfaRow {
    pub(crate) module: &'static str,
    pub(crate) function: &'static str,
    pub(crate) arity: u8,
}

/// Number of registry rows (`MFAS`; a literal so that Aeneas reads the array type, checked
/// against the rows at compile time).
pub const MFAS_COUNT: usize = 309;

/// Fits a program atom id and a stable direct BIF id in one immediate.
pub(crate) const fn call_key(module: u32, id: u16) -> u32 {
    assert!(module < MODULE_LIMIT);
    ((id as u32) << MODULE_BITS) | module
}

/// BIFs the default build's native selector expands inline (not a direct runtime call) when cold
/// code is not compact, as the linear checker's coverage (`mach_verify::linear`) reads them. The
/// certified build (`no_tables`) calls all of them directly instead of inlining, which this table does not say.
/// The selector's own decision is the `match` in `mach::inline_bif::inline_call`, in extracted
/// slices (this table there needs a re-extraction): `inline_bifs_match_the_selector` keeps the rows
/// equal to its patterns, not to what an arm answers. `is_inline_bif` tests membership.
// Read by the mirror tests only (`is_inline_bif` is its row-by-row form).
#[cfg_attr(not(test), allow(dead_code))]
pub(crate) const INLINE_BIFS: [(&str, &str, usize); 28] = [
    ("erlang", "self", 0),
    ("erlang", "hd", 1),
    ("erlang", "tl", 1),
    ("erlang", "not", 1),
    ("erlang", "map_size", 1),
    ("maps", "size", 1),
    ("erlang", "binary_part", 3),
    ("binary", "part", 3),
    ("erlang", "integer_to_binary", 1),
    ("erlang", "binary_to_integer", 1),
    ("erlang", "element", 2),
    ("erlang", "tuple_size", 1),
    ("erlang", "is_map_key", 2),
    ("maps", "is_key", 2),
    ("maps", "find", 2),
    ("erlang", "map_get", 2),
    ("maps", "get", 2),
    ("maps", "get", 3),
    ("maps", "put", 3),
    ("maps", "update", 3),
    ("erlang", "min", 2),
    ("erlang", "max", 2),
    ("erlang", "abs", 1),
    ("erlang", "is_integer", 3),
    ("erlang", "<", 2),
    ("erlang", "=<", 2),
    ("erlang", ">", 2),
    ("erlang", ">=", 2),
];

/// `mod:fun/arity` is a row of `INLINE_BIFS`. Written out row by row (a slice of `&str`
/// tuples is not translated by Aeneas, and neither are `&str` comparisons with `==`), with
/// non-short-circuit `|`; `is_inline_bif_matches_the_table` checks it against `INLINE_BIFS`.
pub(crate) fn is_inline_bif(module: &str, function: &str, arity: usize) -> bool {
    bif_is(module, function, arity, "erlang", "self", 0)
        | bif_is(module, function, arity, "erlang", "hd", 1)
        | bif_is(module, function, arity, "erlang", "tl", 1)
        | bif_is(module, function, arity, "erlang", "not", 1)
        | bif_is(module, function, arity, "erlang", "map_size", 1)
        | bif_is(module, function, arity, "maps", "size", 1)
        | bif_is(module, function, arity, "erlang", "binary_part", 3)
        | bif_is(module, function, arity, "binary", "part", 3)
        | bif_is(module, function, arity, "erlang", "integer_to_binary", 1)
        | bif_is(module, function, arity, "erlang", "binary_to_integer", 1)
        | bif_is(module, function, arity, "erlang", "element", 2)
        | bif_is(module, function, arity, "erlang", "tuple_size", 1)
        | bif_is(module, function, arity, "erlang", "is_map_key", 2)
        | bif_is(module, function, arity, "maps", "is_key", 2)
        | bif_is(module, function, arity, "maps", "find", 2)
        | bif_is(module, function, arity, "erlang", "map_get", 2)
        | bif_is(module, function, arity, "maps", "get", 2)
        | bif_is(module, function, arity, "maps", "get", 3)
        | bif_is(module, function, arity, "maps", "put", 3)
        | bif_is(module, function, arity, "maps", "update", 3)
        | bif_is(module, function, arity, "erlang", "min", 2)
        | bif_is(module, function, arity, "erlang", "max", 2)
        | bif_is(module, function, arity, "erlang", "abs", 1)
        | bif_is(module, function, arity, "erlang", "is_integer", 3)
        | bif_is(module, function, arity, "erlang", "<", 2)
        | bif_is(module, function, arity, "erlang", "=<", 2)
        | bif_is(module, function, arity, "erlang", ">", 2)
        | bif_is(module, function, arity, "erlang", ">=", 2)
}

fn bif_is(module: &str, function: &str, arity: usize, m: &str, f: &str, a: usize) -> bool {
    (arity == a)
        & (crate::beam::keys::cmp_bytes(module.as_bytes(), m.as_bytes()) == 0)
        & (crate::beam::keys::cmp_bytes(function.as_bytes(), f.as_bytes()) == 0)
}

pub const fn split_key(key: u32) -> (u32, usize) {
    (key & (MODULE_LIMIT - 1), (key >> MODULE_BITS) as usize)
}

macro_rules! direct_bifs {
    ($define:ident) => {
        $define! {
            0 => "erlang", "integer_to_binary", 1;
            1 => "erlang", "integer_to_binary", 2;
            2 => "erlang", "binary_to_integer", 1;
            3 => "erlang", "binary_to_integer", 2;
            4 => "erlang", "iolist_to_binary", 1;
            5 => "erlang", "iolist_size", 1;
            6 => "erlang", "iolist_to_iovec", 1;
            7 => "erlang", "list_to_binary", 1;
            8 => "erlang", "monotonic_time", 0;
            9 => "erlang", "monotonic_time", 1;
            10 => "erlang", "convert_time_unit", 3;
            11 => "erlang", "system_time", 0;
            12 => "erlang", "system_time", 1;
            13 => "erlang", "length", 1;
            14 => "erlang", "++", 2;
            15 => "erlang", "--", 2;
            16 => "erlang", "+", 2;
            17 => "erlang", "-", 2;
            18 => "erlang", "-", 1;
            19 => "erlang", "*", 2;
            20 => "erlang", "div", 2;
            21 => "erlang", "rem", 2;
            22 => "erlang", "=/=", 2;
            23 => "erlang", "=:=", 2;
            24 => "erlang", "==", 2;
            25 => "erlang", "/=", 2;
            26 => "erlang", "<", 2;
            27 => "erlang", "=<", 2;
            28 => "erlang", ">", 2;
            29 => "erlang", ">=", 2;
            30 => "erlang", "not", 1;
            31 => "erlang", "and", 2;
            32 => "erlang", "or", 2;
            33 => "erlang", "map_get", 2;
            34 => "erlang", "is_map_key", 2;
            35 => "erlang", "element", 2;
            36 => "erlang", "setelement", 3;
            37 => "erlang", "size", 1;
            38 => "erlang", "self", 0;
            39 => "erlang", "make_ref", 0;
            40 => "erlang", "get", 0;
            41 => "erlang", "get", 1;
            42 => "erlang", "put", 2;
            43 => "erlang", "erase", 0;
            44 => "erlang", "erase", 1;
            45 => "erlang", "send", 2;
            46 => "erlang", "send", 3;
            47 => "erlang", "!", 2;
            48 => "erlang", "atom_to_binary", 1;
            49 => "erlang", "atom_to_binary", 2;
            50 => "erlang", "binary_to_atom", 1;
            51 => "erlang", "binary_to_atom", 2;
            52 => "erlang", "atom_to_list", 1;
            53 => "erlang", "list_to_atom", 1;
            54 => "erlang", "list_to_existing_atom", 1;
            55 => "erlang", "integer_to_list", 1;
            56 => "erlang", "integer_to_list", 2;
            57 => "erlang", "tuple_to_list", 1;
            58 => "erlang", "list_to_tuple", 1;
            59 => "erlang", "system_info", 1;
            60 => "erlang", "term_to_binary", 1;
            61 => "erlang", "term_to_binary", 2;
            62 => "erlang", "binary_to_term", 1;
            63 => "erlang", "binary_to_term", 2;
            64 => "erlang", "decode_packet", 3;
            65 => "lists", "reverse", 1;
            66 => "lists", "reverse", 2;
            67 => "lists", "member", 2;
            68 => "lists", "keyfind", 3;
            69 => "lists", "keymember", 3;
            70 => "lists", "keysearch", 3;
            71 => "maps", "get", 2;
            72 => "maps", "get", 3;
            73 => "maps", "find", 2;
            74 => "maps", "is_key", 2;
            75 => "maps", "put", 3;
            76 => "maps", "update", 3;
            77 => "maps", "remove", 2;
            78 => "maps", "take", 2;
            79 => "maps", "keys", 1;
            80 => "maps", "values", 1;
            81 => "maps", "to_list", 1;
            82 => "maps", "from_list", 1;
            83 => "maps", "new", 0;
            84 => "maps", "merge", 2;
            85 => "maps", "size", 1;
            86 => "maps", "from_keys", 2;
            87 => "binary", "split", 2;
            88 => "binary", "split", 3;
            89 => "binary", "match", 2;
            90 => "binary", "match", 3;
            91 => "binary", "matches", 2;
            92 => "binary", "matches", 3;
            93 => "binary", "compile_pattern", 1;
            94 => "binary", "at", 2;
            95 => "binary", "first", 1;
            96 => "binary", "last", 1;
            97 => "binary", "copy", 1;
            98 => "binary", "copy", 2;
            99 => "binary", "part", 2;
            100 => "binary", "part", 3;
            101 => "ets", "new", 2;
            102 => "ets", "insert", 2;
            103 => "ets", "insert_new", 2;
            104 => "ets", "lookup", 2;
            105 => "ets", "lookup_element", 3;
            106 => "ets", "member", 2;
            107 => "ets", "delete", 1;
            108 => "ets", "delete", 2;
            109 => "ets", "delete_object", 2;
            110 => "ets", "delete_all_objects", 1;
            111 => "ets", "take", 2;
            112 => "ets", "update_counter", 3;
            113 => "ets", "update_element", 3;
            114 => "ets", "info", 1;
            115 => "ets", "info", 2;
            116 => "ets", "tab2list", 1;
            117 => "ets", "first", 1;
            118 => "ets", "last", 1;
            119 => "ets", "next", 2;
            120 => "ets", "prev", 2;
            121 => "ets", "first_lookup", 1;
            122 => "ets", "last_lookup", 1;
            123 => "ets", "next_lookup", 2;
            124 => "ets", "prev_lookup", 2;
            125 => "ets", "select", 1;
            126 => "ets", "select", 2;
            127 => "ets", "select", 3;
            128 => "ets", "select_reverse", 1;
            129 => "ets", "select_reverse", 2;
            130 => "ets", "select_reverse", 3;
            131 => "ets", "select_replace", 2;
            132 => "ets", "select_count", 2;
            133 => "ets", "select_delete", 2;
            134 => "ets", "match", 1;
            135 => "ets", "match", 2;
            136 => "ets", "match", 3;
            137 => "ets", "match_object", 1;
            138 => "ets", "match_object", 2;
            139 => "ets", "match_object", 3;
            140 => "ets", "match_spec_compile", 1;
            141 => "ets", "is_compiled_ms", 1;
            142 => "ets", "match_spec_run_r", 3;
            143 => "ets", "rename", 2;
            144 => "ets", "setopts", 2;
            145 => "ets", "slot", 2;
            146 => "ets", "whereis", 1;
            147 => "ets", "all", 0;
            148 => "ets", "safe_fixtable", 2;
            149 => "persistent_term", "get", 1;
            150 => "persistent_term", "get", 2;
            151 => "erts_internal", "binary_to_integer", 2;
            152 => "erts_internal", "map_next", 3;
            153 => "erts_internal", "cmp_term", 2;
            154 => "re", "import", 1;
            155 => "re", "run", 2;
            156 => "re", "run", 3;
            157 => "erlang", "byte_size", 1;
            158 => "erlang", "bit_size", 1;
            159 => "erlang", "tuple_size", 1;
            160 => "erlang", "map_size", 1;
            161 => "erlang", "hd", 1;
            162 => "erlang", "tl", 1;
            163 => "erlang", "node", 0;
            164 => "erlang", "node", 1;
            165 => "erlang", "is_atom", 1;
            166 => "erlang", "is_binary", 1;
            167 => "erlang", "is_bitstring", 1;
            168 => "erlang", "is_boolean", 1;
            169 => "erlang", "is_float", 1;
            170 => "erlang", "is_function", 1;
            171 => "erlang", "is_function", 2;
            172 => "erlang", "is_integer", 1;
            173 => "erlang", "is_integer", 3;
            174 => "erlang", "is_list", 1;
            175 => "erlang", "is_map", 1;
            176 => "erlang", "is_number", 1;
            177 => "erlang", "is_pid", 1;
            178 => "erlang", "is_port", 1;
            179 => "erlang", "is_reference", 1;
            180 => "erlang", "is_tuple", 1;
            181 => "erlang", "is_record", 2;
            182 => "erlang", "is_record", 3;
            183 => "erlang", "band", 2;
            184 => "erlang", "bor", 2;
            185 => "erlang", "bxor", 2;
            186 => "erlang", "bsl", 2;
            187 => "erlang", "bsr", 2;
            188 => "erlang", "bnot", 1;
            189 => "erlang", "+", 1;
            190 => "erlang", "/", 2;
            191 => "erlang", "abs", 1;
            192 => "erlang", "float", 1;
            193 => "erlang", "trunc", 1;
            194 => "erlang", "round", 1;
            195 => "erlang", "ceil", 1;
            196 => "erlang", "floor", 1;
            197 => "erlang", "max", 2;
            198 => "erlang", "min", 2;
            199 => "erlang", "xor", 2;
            200 => "erlang", "make_tuple", 2;
            201 => "erlang", "make_tuple", 3;
            202 => "erlang", "append_element", 2;
            203 => "erlang", "insert_element", 3;
            204 => "erlang", "delete_element", 2;
            205 => "erlang", "binary_to_existing_atom", 1;
            206 => "erlang", "binary_to_existing_atom", 2;
            207 => "erlang", "list_to_integer", 1;
            208 => "erlang", "list_to_integer", 2;
            209 => "erlang", "binary_to_float", 1;
            210 => "erlang", "list_to_float", 1;
            211 => "erlang", "float_to_binary", 1;
            212 => "erlang", "float_to_binary", 2;
            213 => "erlang", "float_to_list", 1;
            214 => "erlang", "float_to_list", 2;
            215 => "erlang", "binary_to_list", 1;
            216 => "erlang", "binary_to_list", 3;
            217 => "erlang", "bitstring_to_list", 1;
            218 => "erlang", "binary_part", 2;
            219 => "erlang", "binary_part", 3;
            220 => "erlang", "split_binary", 2;
            221 => "erlang", "external_size", 1;
            222 => "erlang", "external_size", 2;
            223 => "erlang", "term_to_iovec", 1;
            224 => "erlang", "term_to_iovec", 2;
            225 => "erlang", "unique_integer", 0;
            226 => "erlang", "unique_integer", 1;
            227 => "erlang", "phash2", 1;
            228 => "erlang", "phash2", 2;
            229 => "erlang", "phash", 2;
            230 => "erlang", "whereis", 1;
            231 => "erlang", "is_process_alive", 1;
            232 => "erlang", "process_flag", 2;
            233 => "erlang", "group_leader", 0;
            234 => "erlang", "monitor", 2;
            235 => "erlang", "monitor", 3;
            236 => "erlang", "demonitor", 1;
            237 => "erlang", "demonitor", 2;
            238 => "erlang", "link", 1;
            239 => "erlang", "unlink", 1;
            240 => "erlang", "alias", 0;
            241 => "erlang", "alias", 1;
            242 => "erlang", "unalias", 1;
            243 => "erlang", "send_after", 3;
            244 => "erlang", "start_timer", 3;
            245 => "erlang", "cancel_timer", 1;
            246 => "erlang", "cancel_timer", 2;
            247 => "erlang", "read_timer", 1;
            248 => "erlang", "read_timer", 2;
            249 => "erlang", "error", 1;
            250 => "erlang", "error", 2;
            251 => "erlang", "error", 3;
            252 => "erlang", "exit", 1;
            253 => "erlang", "exit", 2;
            254 => "erlang", "throw", 1;
            255 => "erlang", "timestamp", 0;
            256 => "erlang", "time_offset", 0;
            257 => "erlang", "time_offset", 1;
            258 => "erlang", "md5", 1;
            259 => "erlang", "crc32", 1;
            260 => "erlang", "crc32", 2;
            261 => "erlang", "adler32", 1;
            262 => "erlang", "adler32", 2;
            263 => "erlang", "port_command", 2;
            264 => "erlang", "port_command", 3;
            265 => "erlang", "port_control", 3;
            266 => "erlang", "port_info", 2;
            267 => "binary", "list_to_bin", 1;
            268 => "binary", "decode_unsigned", 1;
            269 => "binary", "decode_unsigned", 2;
            270 => "binary", "encode_unsigned", 1;
            271 => "binary", "encode_unsigned", 2;
            272 => "binary", "referenced_byte_size", 1;
            273 => "binary", "bin_to_list", 1;
            274 => "binary", "bin_to_list", 2;
            275 => "binary", "bin_to_list", 3;
            276 => "binary", "replace", 3;
            277 => "unicode", "characters_to_binary", 1;
            278 => "unicode", "characters_to_binary", 2;
            279 => "unicode", "characters_to_binary", 3;
            280 => "unicode", "characters_to_list", 1;
            281 => "unicode", "characters_to_list", 2;
            282 => "unicode", "bin_is_7bit", 1;
            283 => "os", "system_time", 0;
            284 => "os", "system_time", 1;
            285 => "os", "timestamp", 0;
            286 => "os", "perf_counter", 0;
            287 => "atomics", "get", 2;
            288 => "atomics", "put", 3;
            289 => "atomics", "add", 3;
            290 => "atomics", "add_get", 3;
            291 => "atomics", "sub", 3;
            292 => "atomics", "sub_get", 3;
            293 => "atomics", "exchange", 3;
            294 => "erts_internal", "counters_add", 3;
            295 => "erts_internal", "counters_get", 2;
            296 => "erts_internal", "counters_put", 3;
            297 => "erts_internal", "port_command", 3;
            298 => "erts_internal", "port_control", 3;
            299 => "erts_internal", "time_unit", 0;
            300 => "erts_internal", "perf_counter_unit", 0;
            301 => "math", "sqrt", 1;
            302 => "math", "floor", 1;
            303 => "math", "ceil", 1;
            304 => "math", "log", 1;
            305 => "math", "log2", 1;
            306 => "math", "log10", 1;
            307 => "math", "exp", 1;
            308 => "math", "pow", 2;
        }
    };
}

// Filter the source rows during macro expansion so each extractor body has
// only one arity's name comparisons, in their original order.
macro_rules! lookup_entry {
    (0, 0, $($entry:tt)*) => { lookup_entry!(@compare $($entry)*); };
    (1, 1, $($entry:tt)*) => { lookup_entry!(@compare $($entry)*); };
    (2, 2, $($entry:tt)*) => { lookup_entry!(@compare $($entry)*); };
    (3, 3, $($entry:tt)*) => { lookup_entry!(@compare $($entry)*); };
    ($wanted:tt, $arity:tt, $($entry:tt)*) => {};
    (@compare $module:ident, $function:ident, $id:literal, $entry_module:literal, $entry_function:literal) => {
        if mfa_names_match($module, $function, $entry_module, $entry_function) {
            return Some($id);
        }
    };
}

fn mfa_names_match(module: &str, function: &str, expected_module: &str, expected_name: &str) -> bool {
    module == expected_module && function == expected_name
}

macro_rules! lookup_group {
    ($wanted:tt, $module:ident, $function:ident; $(($id:literal, $entry_module:literal, $entry_name:literal, $arity:tt))+) => {{
        fn find(_module: &str, _function: &str) -> Option<u16> {
            $(lookup_entry!($wanted, $arity, _module, _function, $id, $entry_module, $entry_name);)+
            None
        }
        if let Some(id) = find($module, $function) {
            return Some(id);
        }
    }};
}

// Each helper checks at most twelve consecutive source rows. Keeping the
// comparisons in these helpers bounds the extractor's per-function state.
macro_rules! lookup_groups {
    ($wanted:tt, $module:ident, $function:ident;
        $a:tt $b:tt $c:tt $d:tt $e:tt $f:tt $g:tt $h:tt $i:tt $j:tt $k:tt $l:tt $($rest:tt)*
    ) => {
        lookup_group!($wanted, $module, $function; $a $b $c $d $e $f $g $h $i $j $k $l);
        lookup_groups!($wanted, $module, $function; $($rest)*);
    };
    ($wanted:tt, $module:ident, $function:ident; $($remaining:tt)+) => {
        lookup_group!($wanted, $module, $function; $($remaining)+);
    };
    ($wanted:tt, $module:ident, $function:ident;) => {};
}

macro_rules! define_lookup_arity {
    ($name:ident, $wanted:tt; $($id:literal => $module:literal, $function:literal, $arity:tt;)*) => {
        fn $name(module: &str, function: &str) -> Option<u16> {
            lookup_groups!($wanted, module, function; $(($id, $module, $function, $arity))*);
            None
        }
    };
}

macro_rules! define_direct_bifs {
    ($($id:literal => $module:literal, $function:literal, $arity:tt;)*) => {
        /// The registry, by id (an array, not a slice: Aeneas extracts a constant array).
        pub const MFAS: [(&str, &str, u8); MFAS_COUNT] = [$(($module, $function, $arity)),*];
        /// `MFAS` as rows of a struct, from the same macro rows (what `mach_verify::cert` reads:
        /// Aeneas translates an array of structs, not of tuples of string slices).
        pub(crate) const MFA_ROWS: [MfaRow; MFAS_COUNT] =
            [$(MfaRow { module: $module, function: $function, arity: $arity }),*];

        define_lookup_arity!(lookup_0, 0; $($id => $module, $function, $arity;)*);
        define_lookup_arity!(lookup_1, 1; $($id => $module, $function, $arity;)*);
        define_lookup_arity!(lookup_2, 2; $($id => $module, $function, $arity;)*);
        define_lookup_arity!(lookup_3, 3; $($id => $module, $function, $arity;)*);

        pub(crate) fn lookup(module: &str, function: &str, arity: usize) -> Option<u16> {
            match arity {
                0 => lookup_0(module, function),
                1 => lookup_1(module, function),
                2 => lookup_2(module, function),
                3 => lookup_3(module, function),
                _ => None,
            }
        }

        const _: () = {
            let ids = [$($id),*];
            assert!(ids.len() == MFAS_COUNT);
            assert!(ids.len() <= (u32::MAX >> MODULE_BITS) as usize + 1);
            let mut i = 0;
            while i < ids.len() {
                assert!(ids[i] == i);
                assert!(MFAS[i].2 as usize <= MAX_ARITY);
                i += 1;
            }
        };
    };
}

direct_bifs!(define_direct_bifs);

#[cfg(test)]
mod tests {
    use super::{lookup, MAX_ARITY, MFAS, MFA_ROWS};

    #[test]
    fn mfa_rows_are_mfas() {
        for (row, &(module, function, arity)) in MFA_ROWS.iter().zip(MFAS.iter()) {
            assert_eq!((row.module, row.function, row.arity), (module, function, arity));
        }
    }

    #[test]
    fn lookup_matches_each_mfa_and_rejects_misses() {
        for (id, &(module, function, arity)) in MFAS.iter().enumerate() {
            assert_eq!(lookup(module, function, arity as usize), Some(id as u16));
            for other_arity in 0..=MAX_ARITY as u8 {
                let expected = MFAS.iter().position(|&mfa| mfa == (module, function, other_arity));
                assert_eq!(lookup(module, function, other_arity as usize), expected.map(|i| i as u16));
            }
        }
        assert_eq!(lookup("erlang", "__missing_direct_bif", 1), None);
        assert_eq!(lookup("__missing_direct_module", "length", 1), None);
        assert_eq!(lookup("erlang", "length", MAX_ARITY + 1), None);
        assert_eq!(lookup("erlang", "length", usize::MAX), None);
    }
}
