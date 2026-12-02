//! Static register-call identifiers shared by the compiler and runtime.
//!
//! Adding an entry opts a registered BIF into the direct call ABI. It must
//! neither run synchronous GC with its arguments still in use nor participate
//! in export resolution or the OTP startup lifecycle. A trap is allowed.
//! IDs are part of the object ABI. Keep the list append-only.
const MODULE_BITS: u32 = 20;
pub const MODULE_LIMIT: u32 = 1 << MODULE_BITS;
pub const MAX_ARITY: usize = 3;

/// Fits a program atom id and a stable direct BIF id in one immediate.
pub(crate) const fn call_key(module: u32, id: u16) -> u32 {
    assert!(module < MODULE_LIMIT);
    ((id as u32) << MODULE_BITS) | module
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
        }
    };
}

macro_rules! define_direct_bifs {
    ($($id:literal => $module:literal, $function:literal, $arity:literal;)*) => {
        pub const MFAS: &[(&str, &str, u8)] = &[$(($module, $function, $arity)),*];

        pub(crate) fn lookup(module: &str, function: &str, arity: usize) -> Option<u16> {
            match (module, function, arity) {
                $(($module, $function, $arity) => Some($id),)*
                _ => None,
            }
        }

        const _: () = {
            let ids = [$($id),*];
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
