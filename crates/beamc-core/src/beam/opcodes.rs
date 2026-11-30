//! OTP 29 external generic opcode table (`genop.tab`, format number 0, opcodes 1..=191).
//!
//! Every entry carries the operand arity used by the compact-term decoder and an
//! operand *kind spec* (one byte per operand) used by the structural validator:
//!
//! | spec | operand kind |
//! |------|--------------|
//! | `L`  | label (`f` tag); `0` means "no fail label" |
//! | `S`  | source operand: register, typed register, atom, nil, integer, literal, float, char |
//! | `D`  | destination register (`x`/`y`, optionally type-tagged) |
//! | `Y`  | `y` register |
//! | `F`  | float register (`fr`) |
//! | `G`  | float register **or** source operand (`fmove`) |
//! | `U`  | unsigned immediate (`u` tag) |
//! | `I`  | import table index (`u` tag) |
//! | `T`  | lambda (`FunT`) table index (`u` tag) |
//! | `N`  | line table index (`u` tag) |
//! | `s`  | string table (`StrT`) byte offset (`u` tag) |
//! | `A`  | atom |
//! | `M`  | heap need: unsigned word count or allocation list |
//! | `B`  | `bs_start_match4` fail operand: label or atom (`no_fail` / `resume`) |
//! | `C`  | `call_fun2` tag: atom (`safe` / `unsafe`) or lambda index |
//! | `l`  | extended list |
//! | `*`  | any operand (only used for obsolete opcodes and `debug_line` kind) |

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct OpInfo {
    pub name: &'static str,
    pub arity: u8,
    pub spec: &'static [u8],
    /// Opcode is no longer emitted by OTP >= 23 compilers and is rejected by the OTP 29 loader.
    pub obsolete: bool,
}

pub const MAX_GENERIC_OPCODE: u32 = 191;

pub const OP_LABEL: u16 = 1;
pub const OP_FUNC_INFO: u16 = 2;
pub const OP_INT_CODE_END: u16 = 3;
pub const OP_CALL: u16 = 4;
pub const OP_CALL_LAST: u16 = 5;
pub const OP_CALL_ONLY: u16 = 6;
pub const OP_CALL_EXT: u16 = 7;
pub const OP_CALL_EXT_LAST: u16 = 8;
pub const OP_BIF0: u16 = 9;
pub const OP_BIF1: u16 = 10;
pub const OP_BIF2: u16 = 11;
pub const OP_ALLOCATE: u16 = 12;
pub const OP_ALLOCATE_HEAP: u16 = 13;
pub const OP_ALLOCATE_ZERO: u16 = 14;
pub const OP_ALLOCATE_HEAP_ZERO: u16 = 15;
pub const OP_TEST_HEAP: u16 = 16;
pub const OP_INIT: u16 = 17;
pub const OP_DEALLOCATE: u16 = 18;
pub const OP_RETURN: u16 = 19;
pub const OP_SEND: u16 = 20;
pub const OP_REMOVE_MESSAGE: u16 = 21;
pub const OP_TIMEOUT: u16 = 22;
pub const OP_LOOP_REC: u16 = 23;
pub const OP_LOOP_REC_END: u16 = 24;
pub const OP_WAIT: u16 = 25;
pub const OP_WAIT_TIMEOUT: u16 = 26;
pub const OP_IS_LT: u16 = 39;
pub const OP_IS_GE: u16 = 40;
pub const OP_IS_EQ: u16 = 41;
pub const OP_IS_NE: u16 = 42;
pub const OP_IS_EQ_EXACT: u16 = 43;
pub const OP_IS_NE_EXACT: u16 = 44;
pub const OP_IS_INTEGER: u16 = 45;
pub const OP_IS_FLOAT: u16 = 46;
pub const OP_IS_NUMBER: u16 = 47;
pub const OP_IS_ATOM: u16 = 48;
pub const OP_IS_PID: u16 = 49;
pub const OP_IS_REFERENCE: u16 = 50;
pub const OP_IS_PORT: u16 = 51;
pub const OP_IS_NIL: u16 = 52;
pub const OP_IS_BINARY: u16 = 53;
pub const OP_IS_LIST: u16 = 55;
pub const OP_IS_NONEMPTY_LIST: u16 = 56;
pub const OP_IS_TUPLE: u16 = 57;
pub const OP_TEST_ARITY: u16 = 58;
pub const OP_SELECT_VAL: u16 = 59;
pub const OP_SELECT_TUPLE_ARITY: u16 = 60;
pub const OP_JUMP: u16 = 61;
pub const OP_CATCH: u16 = 62;
pub const OP_CATCH_END: u16 = 63;
pub const OP_MOVE: u16 = 64;
pub const OP_GET_LIST: u16 = 65;
pub const OP_GET_TUPLE_ELEMENT: u16 = 66;
pub const OP_SET_TUPLE_ELEMENT: u16 = 67;
pub const OP_PUT_LIST: u16 = 69;
pub const OP_BADMATCH: u16 = 72;
pub const OP_IF_END: u16 = 73;
pub const OP_CASE_END: u16 = 74;
pub const OP_CALL_FUN: u16 = 75;
pub const OP_IS_FUNCTION: u16 = 77;
pub const OP_CALL_EXT_ONLY: u16 = 78;
pub const OP_FCLEARERROR: u16 = 94;
pub const OP_FCHECKERROR: u16 = 95;
pub const OP_FMOVE: u16 = 96;
pub const OP_FCONV: u16 = 97;
pub const OP_FADD: u16 = 98;
pub const OP_FSUB: u16 = 99;
pub const OP_FMUL: u16 = 100;
pub const OP_FDIV: u16 = 101;
pub const OP_FNEGATE: u16 = 102;
pub const OP_TRY: u16 = 104;
pub const OP_TRY_END: u16 = 105;
pub const OP_TRY_CASE: u16 = 106;
pub const OP_TRY_CASE_END: u16 = 107;
pub const OP_RAISE: u16 = 108;
pub const OP_BS_INIT2: u16 = 109;
pub const OP_BS_ADD: u16 = 111;
pub const OP_APPLY: u16 = 112;
pub const OP_APPLY_LAST: u16 = 113;
pub const OP_IS_BOOLEAN: u16 = 114;
pub const OP_IS_FUNCTION2: u16 = 115;
pub const OP_BS_GET_INTEGER2: u16 = 117;
pub const OP_BS_GET_FLOAT2: u16 = 118;
pub const OP_BS_GET_BINARY2: u16 = 119;
pub const OP_BS_SKIP_BITS2: u16 = 120;
pub const OP_BS_TEST_TAIL2: u16 = 121;
pub const OP_GC_BIF1: u16 = 124;
pub const OP_GC_BIF2: u16 = 125;
pub const OP_IS_BITSTR: u16 = 129;
pub const OP_BS_TEST_UNIT: u16 = 131;
pub const OP_BS_MATCH_STRING: u16 = 132;
pub const OP_BS_INIT_WRITABLE: u16 = 133;
pub const OP_BS_APPEND: u16 = 134;
pub const OP_BS_PRIVATE_APPEND: u16 = 135;
pub const OP_TRIM: u16 = 136;
pub const OP_BS_INIT_BITS: u16 = 137;
pub const OP_BS_GET_UTF8: u16 = 138;
pub const OP_BS_SKIP_UTF8: u16 = 139;
pub const OP_BS_GET_UTF16: u16 = 140;
pub const OP_BS_SKIP_UTF16: u16 = 141;
pub const OP_BS_GET_UTF32: u16 = 142;
pub const OP_BS_SKIP_UTF32: u16 = 143;
pub const OP_BS_UTF8_SIZE: u16 = 144;
pub const OP_BS_PUT_UTF8: u16 = 145;
pub const OP_BS_UTF16_SIZE: u16 = 146;
pub const OP_BS_PUT_UTF16: u16 = 147;
pub const OP_BS_PUT_UTF32: u16 = 148;
pub const OP_ON_LOAD: u16 = 149;
pub const OP_GC_BIF3: u16 = 152;
pub const OP_LINE: u16 = 153;
pub const OP_PUT_MAP_ASSOC: u16 = 154;
pub const OP_PUT_MAP_EXACT: u16 = 155;
pub const OP_IS_MAP: u16 = 156;
pub const OP_HAS_MAP_FIELDS: u16 = 157;
pub const OP_GET_MAP_ELEMENTS: u16 = 158;
pub const OP_IS_TAGGED_TUPLE: u16 = 159;
pub const OP_BUILD_STACKTRACE: u16 = 160;
pub const OP_RAW_RAISE: u16 = 161;
pub const OP_GET_HD: u16 = 162;
pub const OP_GET_TL: u16 = 163;
pub const OP_PUT_TUPLE2: u16 = 164;
pub const OP_BS_GET_TAIL: u16 = 165;
pub const OP_BS_START_MATCH3: u16 = 166;
pub const OP_BS_GET_POSITION: u16 = 167;
pub const OP_BS_SET_POSITION: u16 = 168;
pub const OP_SWAP: u16 = 169;
pub const OP_BS_START_MATCH4: u16 = 170;
pub const OP_MAKE_FUN3: u16 = 171;
pub const OP_INIT_YREGS: u16 = 172;
pub const OP_RECV_MARKER_BIND: u16 = 173;
pub const OP_RECV_MARKER_CLEAR: u16 = 174;
pub const OP_RECV_MARKER_RESERVE: u16 = 175;
pub const OP_RECV_MARKER_USE: u16 = 176;
pub const OP_BS_CREATE_BIN: u16 = 177;
pub const OP_CALL_FUN2: u16 = 178;
pub const OP_NIF_START: u16 = 179;
pub const OP_BADRECORD: u16 = 180;
pub const OP_UPDATE_RECORD: u16 = 181;
pub const OP_BS_MATCH: u16 = 182;
pub const OP_EXECUTABLE_LINE: u16 = 183;
pub const OP_DEBUG_LINE: u16 = 184;
pub const OP_BIF3: u16 = 185;
pub const OP_IS_ANY_NATIVE_RECORD: u16 = 186;
pub const OP_IS_NATIVE_RECORD: u16 = 187;
pub const OP_GET_RECORD_ELEMENTS: u16 = 188;
pub const OP_PUT_RECORD: u16 = 189;
pub const OP_IS_RECORD_ACCESSIBLE: u16 = 190;
pub const OP_GET_RECORD_FIELD: u16 = 191;

const fn op(name: &'static str, arity: u8, spec: &'static [u8]) -> OpInfo {
    OpInfo {
        name,
        arity,
        spec,
        obsolete: false,
    }
}

const fn old(name: &'static str, arity: u8, spec: &'static [u8]) -> OpInfo {
    OpInfo {
        name,
        arity,
        spec,
        obsolete: true,
    }
}

/// Indexed by opcode number; entry 0 is a placeholder (opcode 0 is invalid).
pub const OPCODES: [OpInfo; 192] = [
    old("<invalid>", 0, b""),
    op("label", 1, b"U"),
    op("func_info", 3, b"AAU"),
    op("int_code_end", 0, b""),
    op("call", 2, b"UL"),
    op("call_last", 3, b"ULU"),
    op("call_only", 2, b"UL"),
    op("call_ext", 2, b"UI"),
    op("call_ext_last", 3, b"UIU"),
    op("bif0", 2, b"ID"),
    op("bif1", 4, b"LISD"),
    op("bif2", 5, b"LISSD"),
    op("allocate", 2, b"UU"),
    op("allocate_heap", 3, b"UMU"),
    op("allocate_zero", 2, b"UU"),
    op("allocate_heap_zero", 3, b"UMU"),
    op("test_heap", 2, b"MU"),
    op("init", 1, b"D"),
    op("deallocate", 1, b"U"),
    op("return", 0, b""),
    op("send", 0, b""),
    op("remove_message", 0, b""),
    op("timeout", 0, b""),
    op("loop_rec", 2, b"LD"),
    op("loop_rec_end", 1, b"L"),
    op("wait", 1, b"L"),
    op("wait_timeout", 2, b"LS"),
    old("m_plus", 4, b"LSSD"),
    old("m_minus", 4, b"LSSD"),
    old("m_times", 4, b"LSSD"),
    old("m_div", 4, b"LSSD"),
    old("int_div", 4, b"LSSD"),
    old("int_rem", 4, b"LSSD"),
    old("int_band", 4, b"LSSD"),
    old("int_bor", 4, b"LSSD"),
    old("int_bxor", 4, b"LSSD"),
    old("int_bsl", 4, b"LSSD"),
    old("int_bsr", 4, b"LSSD"),
    old("int_bnot", 3, b"LSD"),
    op("is_lt", 3, b"LSS"),
    op("is_ge", 3, b"LSS"),
    op("is_eq", 3, b"LSS"),
    op("is_ne", 3, b"LSS"),
    op("is_eq_exact", 3, b"LSS"),
    op("is_ne_exact", 3, b"LSS"),
    op("is_integer", 2, b"LS"),
    op("is_float", 2, b"LS"),
    op("is_number", 2, b"LS"),
    op("is_atom", 2, b"LS"),
    op("is_pid", 2, b"LS"),
    op("is_reference", 2, b"LS"),
    op("is_port", 2, b"LS"),
    op("is_nil", 2, b"LS"),
    op("is_binary", 2, b"LS"),
    old("is_constant", 2, b"LS"),
    op("is_list", 2, b"LS"),
    op("is_nonempty_list", 2, b"LS"),
    op("is_tuple", 2, b"LS"),
    op("test_arity", 3, b"LSU"),
    op("select_val", 3, b"SLl"),
    op("select_tuple_arity", 3, b"SLl"),
    op("jump", 1, b"L"),
    op("catch", 2, b"YL"),
    op("catch_end", 1, b"Y"),
    op("move", 2, b"SD"),
    op("get_list", 3, b"SDD"),
    op("get_tuple_element", 3, b"SUD"),
    op("set_tuple_element", 3, b"SSU"),
    old("put_string", 3, b"UsD"),
    op("put_list", 3, b"SSD"),
    old("put_tuple", 2, b"UD"),
    old("put", 1, b"S"),
    op("badmatch", 1, b"S"),
    op("if_end", 0, b""),
    op("case_end", 1, b"S"),
    op("call_fun", 1, b"U"),
    old("make_fun", 3, b"***"),
    op("is_function", 2, b"LS"),
    op("call_ext_only", 2, b"UI"),
    old("bs_start_match", 2, b"**"),
    old("bs_get_integer", 5, b"*****"),
    old("bs_get_float", 5, b"*****"),
    old("bs_get_binary", 5, b"*****"),
    old("bs_skip_bits", 4, b"****"),
    old("bs_test_tail", 2, b"**"),
    old("bs_save", 1, b"*"),
    old("bs_restore", 1, b"*"),
    old("bs_init", 2, b"**"),
    old("bs_final", 2, b"**"),
    old("bs_put_integer", 5, b"*****"),
    old("bs_put_binary", 5, b"*****"),
    old("bs_put_float", 5, b"*****"),
    old("bs_put_string", 2, b"**"),
    old("bs_need_buf", 1, b"*"),
    op("fclearerror", 0, b""),
    op("fcheckerror", 1, b"L"),
    op("fmove", 2, b"GG"),
    op("fconv", 2, b"SF"),
    op("fadd", 4, b"LFFF"),
    op("fsub", 4, b"LFFF"),
    op("fmul", 4, b"LFFF"),
    op("fdiv", 4, b"LFFF"),
    op("fnegate", 3, b"LFF"),
    old("make_fun2", 1, b"T"),
    op("try", 2, b"YL"),
    op("try_end", 1, b"Y"),
    op("try_case", 1, b"Y"),
    op("try_case_end", 1, b"S"),
    op("raise", 2, b"SS"),
    op("bs_init2", 6, b"LSUUUD"),
    old("bs_bits_to_bytes", 3, b"LSD"),
    op("bs_add", 5, b"LSSUD"),
    op("apply", 1, b"U"),
    op("apply_last", 2, b"UU"),
    op("is_boolean", 2, b"LS"),
    op("is_function2", 3, b"LSS"),
    old("bs_start_match2", 5, b"LSUUD"),
    op("bs_get_integer2", 7, b"LSUSUUD"),
    op("bs_get_float2", 7, b"LSUSUUD"),
    op("bs_get_binary2", 7, b"LSUSUUD"),
    op("bs_skip_bits2", 5, b"LSSUU"),
    op("bs_test_tail2", 3, b"LSU"),
    old("bs_save2", 2, b"S*"),
    old("bs_restore2", 2, b"S*"),
    op("gc_bif1", 5, b"LUISD"),
    op("gc_bif2", 6, b"LUISSD"),
    old("bs_final2", 2, b"**"),
    old("bs_bits_to_bytes2", 2, b"**"),
    old("put_literal", 2, b"**"),
    op("is_bitstr", 2, b"LS"),
    old("bs_context_to_binary", 1, b"S"),
    op("bs_test_unit", 3, b"LSU"),
    op("bs_match_string", 4, b"LSUs"),
    op("bs_init_writable", 0, b""),
    op("bs_append", 8, b"LSUUUSUD"),
    op("bs_private_append", 6, b"LSUSUD"),
    op("trim", 2, b"UU"),
    op("bs_init_bits", 6, b"LSUUUD"),
    op("bs_get_utf8", 5, b"LSUUD"),
    op("bs_skip_utf8", 4, b"LSUU"),
    op("bs_get_utf16", 5, b"LSUUD"),
    op("bs_skip_utf16", 4, b"LSUU"),
    op("bs_get_utf32", 5, b"LSUUD"),
    op("bs_skip_utf32", 4, b"LSUU"),
    op("bs_utf8_size", 3, b"LSD"),
    op("bs_put_utf8", 3, b"LUS"),
    op("bs_utf16_size", 3, b"LSD"),
    op("bs_put_utf16", 3, b"LUS"),
    op("bs_put_utf32", 3, b"LUS"),
    op("on_load", 0, b""),
    old("recv_mark", 1, b"L"),
    old("recv_set", 1, b"L"),
    op("gc_bif3", 7, b"LUISSSD"),
    op("line", 1, b"N"),
    op("put_map_assoc", 5, b"LSDUl"),
    op("put_map_exact", 5, b"LSDUl"),
    op("is_map", 2, b"LS"),
    op("has_map_fields", 3, b"LSl"),
    op("get_map_elements", 3, b"LSl"),
    op("is_tagged_tuple", 4, b"LSUA"),
    op("build_stacktrace", 0, b""),
    op("raw_raise", 0, b""),
    op("get_hd", 2, b"SD"),
    op("get_tl", 2, b"SD"),
    op("put_tuple2", 2, b"Dl"),
    op("bs_get_tail", 3, b"SDU"),
    op("bs_start_match3", 4, b"LSUD"),
    op("bs_get_position", 3, b"SDU"),
    op("bs_set_position", 2, b"SS"),
    op("swap", 2, b"DD"),
    op("bs_start_match4", 4, b"BUSD"),
    op("make_fun3", 3, b"TDl"),
    op("init_yregs", 1, b"l"),
    op("recv_marker_bind", 2, b"SS"),
    op("recv_marker_clear", 1, b"S"),
    op("recv_marker_reserve", 1, b"D"),
    op("recv_marker_use", 1, b"S"),
    op("bs_create_bin", 6, b"LMUUDl"),
    op("call_fun2", 3, b"CUS"),
    op("nif_start", 0, b""),
    op("badrecord", 1, b"S"),
    op("update_record", 5, b"AUSDl"),
    op("bs_match", 3, b"LSl"),
    op("executable_line", 2, b"NU"),
    op("debug_line", 4, b"*NUU"),
    op("bif3", 6, b"LISSSD"),
    op("is_any_native_record", 2, b"LS"),
    op("is_native_record", 4, b"LSAA"),
    op("get_record_elements", 3, b"LSl"),
    op("put_record", 6, b"LSSDUl"),
    op("is_record_accessible", 3, b"LSS"),
    op("get_record_field", 5, b"LSSSD"),
];

/// Look up the opcode info; `None` for opcode 0 or opcodes beyond OTP 29's table.
pub fn op_info(opcode: u32) -> Option<OpInfo> {
    if opcode == 0 || opcode > MAX_GENERIC_OPCODE {
        None
    } else {
        Some(OPCODES[opcode as usize])
    }
}
