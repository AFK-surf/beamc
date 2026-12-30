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
    pub spec: &'static str,
    /// Rejected by the OTP 29 loader (no longer emitted by OTP >= 23 compilers); `validate`
    /// rejects every instruction with this flag, so the rule is exactly the loader's.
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

/// Indexed by opcode number; entry 0 is a placeholder (opcode 0 is invalid).
pub const OPCODES: [OpInfo; 192] = [
    OpInfo {
        name: "<invalid>",
        arity: 0,
        spec: "",
        obsolete: true,
    },
    OpInfo {
        name: "label",
        arity: 1,
        spec: "U",
        obsolete: false,
    },
    OpInfo {
        name: "func_info",
        arity: 3,
        spec: "AAU",
        obsolete: false,
    },
    OpInfo {
        name: "int_code_end",
        arity: 0,
        spec: "",
        obsolete: false,
    },
    OpInfo {
        name: "call",
        arity: 2,
        spec: "UL",
        obsolete: false,
    },
    OpInfo {
        name: "call_last",
        arity: 3,
        spec: "ULU",
        obsolete: false,
    },
    OpInfo {
        name: "call_only",
        arity: 2,
        spec: "UL",
        obsolete: false,
    },
    OpInfo {
        name: "call_ext",
        arity: 2,
        spec: "UI",
        obsolete: false,
    },
    OpInfo {
        name: "call_ext_last",
        arity: 3,
        spec: "UIU",
        obsolete: false,
    },
    OpInfo {
        name: "bif0",
        arity: 2,
        spec: "ID",
        obsolete: false,
    },
    OpInfo {
        name: "bif1",
        arity: 4,
        spec: "LISD",
        obsolete: false,
    },
    OpInfo {
        name: "bif2",
        arity: 5,
        spec: "LISSD",
        obsolete: false,
    },
    OpInfo {
        name: "allocate",
        arity: 2,
        spec: "UU",
        obsolete: false,
    },
    OpInfo {
        name: "allocate_heap",
        arity: 3,
        spec: "UMU",
        obsolete: false,
    },
    OpInfo {
        name: "allocate_zero",
        arity: 2,
        spec: "UU",
        obsolete: true,
    },
    OpInfo {
        name: "allocate_heap_zero",
        arity: 3,
        spec: "UMU",
        obsolete: true,
    },
    OpInfo {
        name: "test_heap",
        arity: 2,
        spec: "MU",
        obsolete: false,
    },
    OpInfo {
        name: "init",
        arity: 1,
        spec: "D",
        obsolete: true,
    },
    OpInfo {
        name: "deallocate",
        arity: 1,
        spec: "U",
        obsolete: false,
    },
    OpInfo {
        name: "return",
        arity: 0,
        spec: "",
        obsolete: false,
    },
    OpInfo {
        name: "send",
        arity: 0,
        spec: "",
        obsolete: false,
    },
    OpInfo {
        name: "remove_message",
        arity: 0,
        spec: "",
        obsolete: false,
    },
    OpInfo {
        name: "timeout",
        arity: 0,
        spec: "",
        obsolete: false,
    },
    OpInfo {
        name: "loop_rec",
        arity: 2,
        spec: "LD",
        obsolete: false,
    },
    OpInfo {
        name: "loop_rec_end",
        arity: 1,
        spec: "L",
        obsolete: false,
    },
    OpInfo {
        name: "wait",
        arity: 1,
        spec: "L",
        obsolete: false,
    },
    OpInfo {
        name: "wait_timeout",
        arity: 2,
        spec: "LS",
        obsolete: false,
    },
    OpInfo {
        name: "m_plus",
        arity: 4,
        spec: "LSSD",
        obsolete: true,
    },
    OpInfo {
        name: "m_minus",
        arity: 4,
        spec: "LSSD",
        obsolete: true,
    },
    OpInfo {
        name: "m_times",
        arity: 4,
        spec: "LSSD",
        obsolete: true,
    },
    OpInfo {
        name: "m_div",
        arity: 4,
        spec: "LSSD",
        obsolete: true,
    },
    OpInfo {
        name: "int_div",
        arity: 4,
        spec: "LSSD",
        obsolete: true,
    },
    OpInfo {
        name: "int_rem",
        arity: 4,
        spec: "LSSD",
        obsolete: true,
    },
    OpInfo {
        name: "int_band",
        arity: 4,
        spec: "LSSD",
        obsolete: true,
    },
    OpInfo {
        name: "int_bor",
        arity: 4,
        spec: "LSSD",
        obsolete: true,
    },
    OpInfo {
        name: "int_bxor",
        arity: 4,
        spec: "LSSD",
        obsolete: true,
    },
    OpInfo {
        name: "int_bsl",
        arity: 4,
        spec: "LSSD",
        obsolete: true,
    },
    OpInfo {
        name: "int_bsr",
        arity: 4,
        spec: "LSSD",
        obsolete: true,
    },
    OpInfo {
        name: "int_bnot",
        arity: 3,
        spec: "LSD",
        obsolete: true,
    },
    OpInfo {
        name: "is_lt",
        arity: 3,
        spec: "LSS",
        obsolete: false,
    },
    OpInfo {
        name: "is_ge",
        arity: 3,
        spec: "LSS",
        obsolete: false,
    },
    OpInfo {
        name: "is_eq",
        arity: 3,
        spec: "LSS",
        obsolete: false,
    },
    OpInfo {
        name: "is_ne",
        arity: 3,
        spec: "LSS",
        obsolete: false,
    },
    OpInfo {
        name: "is_eq_exact",
        arity: 3,
        spec: "LSS",
        obsolete: false,
    },
    OpInfo {
        name: "is_ne_exact",
        arity: 3,
        spec: "LSS",
        obsolete: false,
    },
    OpInfo {
        name: "is_integer",
        arity: 2,
        spec: "LS",
        obsolete: false,
    },
    OpInfo {
        name: "is_float",
        arity: 2,
        spec: "LS",
        obsolete: false,
    },
    OpInfo {
        name: "is_number",
        arity: 2,
        spec: "LS",
        obsolete: false,
    },
    OpInfo {
        name: "is_atom",
        arity: 2,
        spec: "LS",
        obsolete: false,
    },
    OpInfo {
        name: "is_pid",
        arity: 2,
        spec: "LS",
        obsolete: false,
    },
    OpInfo {
        name: "is_reference",
        arity: 2,
        spec: "LS",
        obsolete: false,
    },
    OpInfo {
        name: "is_port",
        arity: 2,
        spec: "LS",
        obsolete: false,
    },
    OpInfo {
        name: "is_nil",
        arity: 2,
        spec: "LS",
        obsolete: false,
    },
    OpInfo {
        name: "is_binary",
        arity: 2,
        spec: "LS",
        obsolete: false,
    },
    OpInfo {
        name: "is_constant",
        arity: 2,
        spec: "LS",
        obsolete: true,
    },
    OpInfo {
        name: "is_list",
        arity: 2,
        spec: "LS",
        obsolete: false,
    },
    OpInfo {
        name: "is_nonempty_list",
        arity: 2,
        spec: "LS",
        obsolete: false,
    },
    OpInfo {
        name: "is_tuple",
        arity: 2,
        spec: "LS",
        obsolete: false,
    },
    OpInfo {
        name: "test_arity",
        arity: 3,
        spec: "LSU",
        obsolete: false,
    },
    OpInfo {
        name: "select_val",
        arity: 3,
        spec: "SLl",
        obsolete: false,
    },
    OpInfo {
        name: "select_tuple_arity",
        arity: 3,
        spec: "SLl",
        obsolete: false,
    },
    OpInfo {
        name: "jump",
        arity: 1,
        spec: "L",
        obsolete: false,
    },
    OpInfo {
        name: "catch",
        arity: 2,
        spec: "YL",
        obsolete: false,
    },
    OpInfo {
        name: "catch_end",
        arity: 1,
        spec: "Y",
        obsolete: false,
    },
    OpInfo {
        name: "move",
        arity: 2,
        spec: "SD",
        obsolete: false,
    },
    OpInfo {
        name: "get_list",
        arity: 3,
        spec: "SDD",
        obsolete: false,
    },
    OpInfo {
        name: "get_tuple_element",
        arity: 3,
        spec: "SUD",
        obsolete: false,
    },
    OpInfo {
        name: "set_tuple_element",
        arity: 3,
        spec: "SSU",
        obsolete: false,
    },
    OpInfo {
        name: "put_string",
        arity: 3,
        spec: "UsD",
        obsolete: true,
    },
    OpInfo {
        name: "put_list",
        arity: 3,
        spec: "SSD",
        obsolete: false,
    },
    OpInfo {
        name: "put_tuple",
        arity: 2,
        spec: "UD",
        obsolete: true,
    },
    OpInfo {
        name: "put",
        arity: 1,
        spec: "S",
        obsolete: true,
    },
    OpInfo {
        name: "badmatch",
        arity: 1,
        spec: "S",
        obsolete: false,
    },
    OpInfo {
        name: "if_end",
        arity: 0,
        spec: "",
        obsolete: false,
    },
    OpInfo {
        name: "case_end",
        arity: 1,
        spec: "S",
        obsolete: false,
    },
    OpInfo {
        name: "call_fun",
        arity: 1,
        spec: "U",
        obsolete: false,
    },
    OpInfo {
        name: "make_fun",
        arity: 3,
        spec: "***",
        obsolete: true,
    },
    OpInfo {
        name: "is_function",
        arity: 2,
        spec: "LS",
        obsolete: false,
    },
    OpInfo {
        name: "call_ext_only",
        arity: 2,
        spec: "UI",
        obsolete: false,
    },
    OpInfo {
        name: "bs_start_match",
        arity: 2,
        spec: "**",
        obsolete: true,
    },
    OpInfo {
        name: "bs_get_integer",
        arity: 5,
        spec: "*****",
        obsolete: true,
    },
    OpInfo {
        name: "bs_get_float",
        arity: 5,
        spec: "*****",
        obsolete: true,
    },
    OpInfo {
        name: "bs_get_binary",
        arity: 5,
        spec: "*****",
        obsolete: true,
    },
    OpInfo {
        name: "bs_skip_bits",
        arity: 4,
        spec: "****",
        obsolete: true,
    },
    OpInfo {
        name: "bs_test_tail",
        arity: 2,
        spec: "**",
        obsolete: true,
    },
    OpInfo {
        name: "bs_save",
        arity: 1,
        spec: "*",
        obsolete: true,
    },
    OpInfo {
        name: "bs_restore",
        arity: 1,
        spec: "*",
        obsolete: true,
    },
    OpInfo {
        name: "bs_init",
        arity: 2,
        spec: "**",
        obsolete: true,
    },
    OpInfo {
        name: "bs_final",
        arity: 2,
        spec: "**",
        obsolete: true,
    },
    OpInfo {
        name: "bs_put_integer",
        arity: 5,
        spec: "*****",
        obsolete: true,
    },
    OpInfo {
        name: "bs_put_binary",
        arity: 5,
        spec: "*****",
        obsolete: true,
    },
    OpInfo {
        name: "bs_put_float",
        arity: 5,
        spec: "*****",
        obsolete: true,
    },
    OpInfo {
        name: "bs_put_string",
        arity: 2,
        spec: "**",
        obsolete: true,
    },
    OpInfo {
        name: "bs_need_buf",
        arity: 1,
        spec: "*",
        obsolete: true,
    },
    OpInfo {
        name: "fclearerror",
        arity: 0,
        spec: "",
        obsolete: true,
    },
    OpInfo {
        name: "fcheckerror",
        arity: 1,
        spec: "L",
        obsolete: true,
    },
    OpInfo {
        name: "fmove",
        arity: 2,
        spec: "GG",
        obsolete: false,
    },
    OpInfo {
        name: "fconv",
        arity: 2,
        spec: "SF",
        obsolete: false,
    },
    OpInfo {
        name: "fadd",
        arity: 4,
        spec: "LFFF",
        obsolete: false,
    },
    OpInfo {
        name: "fsub",
        arity: 4,
        spec: "LFFF",
        obsolete: false,
    },
    OpInfo {
        name: "fmul",
        arity: 4,
        spec: "LFFF",
        obsolete: false,
    },
    OpInfo {
        name: "fdiv",
        arity: 4,
        spec: "LFFF",
        obsolete: false,
    },
    OpInfo {
        name: "fnegate",
        arity: 3,
        spec: "LFF",
        obsolete: false,
    },
    OpInfo {
        name: "make_fun2",
        arity: 1,
        spec: "T",
        obsolete: true,
    },
    OpInfo {
        name: "try",
        arity: 2,
        spec: "YL",
        obsolete: false,
    },
    OpInfo {
        name: "try_end",
        arity: 1,
        spec: "Y",
        obsolete: false,
    },
    OpInfo {
        name: "try_case",
        arity: 1,
        spec: "Y",
        obsolete: false,
    },
    OpInfo {
        name: "try_case_end",
        arity: 1,
        spec: "S",
        obsolete: false,
    },
    OpInfo {
        name: "raise",
        arity: 2,
        spec: "SS",
        obsolete: false,
    },
    OpInfo {
        name: "bs_init2",
        arity: 6,
        spec: "LSUUUD",
        obsolete: false,
    },
    OpInfo {
        name: "bs_bits_to_bytes",
        arity: 3,
        spec: "LSD",
        obsolete: true,
    },
    OpInfo {
        name: "bs_add",
        arity: 5,
        spec: "LSSUD",
        obsolete: false,
    },
    OpInfo {
        name: "apply",
        arity: 1,
        spec: "U",
        obsolete: false,
    },
    OpInfo {
        name: "apply_last",
        arity: 2,
        spec: "UU",
        obsolete: false,
    },
    OpInfo {
        name: "is_boolean",
        arity: 2,
        spec: "LS",
        obsolete: false,
    },
    OpInfo {
        name: "is_function2",
        arity: 3,
        spec: "LSS",
        obsolete: false,
    },
    OpInfo {
        name: "bs_start_match2",
        arity: 5,
        spec: "LSUUD",
        obsolete: true,
    },
    OpInfo {
        name: "bs_get_integer2",
        arity: 7,
        spec: "LSUSUUD",
        obsolete: false,
    },
    OpInfo {
        name: "bs_get_float2",
        arity: 7,
        spec: "LSUSUUD",
        obsolete: false,
    },
    OpInfo {
        name: "bs_get_binary2",
        arity: 7,
        spec: "LSUSUUD",
        obsolete: false,
    },
    OpInfo {
        name: "bs_skip_bits2",
        arity: 5,
        spec: "LSSUU",
        obsolete: false,
    },
    OpInfo {
        name: "bs_test_tail2",
        arity: 3,
        spec: "LSU",
        obsolete: false,
    },
    OpInfo {
        name: "bs_save2",
        arity: 2,
        spec: "S*",
        obsolete: true,
    },
    OpInfo {
        name: "bs_restore2",
        arity: 2,
        spec: "S*",
        obsolete: true,
    },
    OpInfo {
        name: "gc_bif1",
        arity: 5,
        spec: "LUISD",
        obsolete: false,
    },
    OpInfo {
        name: "gc_bif2",
        arity: 6,
        spec: "LUISSD",
        obsolete: false,
    },
    OpInfo {
        name: "bs_final2",
        arity: 2,
        spec: "**",
        obsolete: true,
    },
    OpInfo {
        name: "bs_bits_to_bytes2",
        arity: 2,
        spec: "**",
        obsolete: true,
    },
    OpInfo {
        name: "put_literal",
        arity: 2,
        spec: "**",
        obsolete: true,
    },
    OpInfo {
        name: "is_bitstr",
        arity: 2,
        spec: "LS",
        obsolete: false,
    },
    OpInfo {
        name: "bs_context_to_binary",
        arity: 1,
        spec: "S",
        obsolete: true,
    },
    OpInfo {
        name: "bs_test_unit",
        arity: 3,
        spec: "LSU",
        obsolete: true,
    },
    OpInfo {
        name: "bs_match_string",
        arity: 4,
        spec: "LSUs",
        obsolete: false,
    },
    OpInfo {
        name: "bs_init_writable",
        arity: 0,
        spec: "",
        obsolete: false,
    },
    OpInfo {
        name: "bs_append",
        arity: 8,
        spec: "LSUUUSUD",
        obsolete: false,
    },
    OpInfo {
        name: "bs_private_append",
        arity: 6,
        spec: "LSUSUD",
        obsolete: false,
    },
    OpInfo {
        name: "trim",
        arity: 2,
        spec: "UU",
        obsolete: false,
    },
    OpInfo {
        name: "bs_init_bits",
        arity: 6,
        spec: "LSUUUD",
        obsolete: false,
    },
    OpInfo {
        name: "bs_get_utf8",
        arity: 5,
        spec: "LSUUD",
        obsolete: false,
    },
    OpInfo {
        name: "bs_skip_utf8",
        arity: 4,
        spec: "LSUU",
        obsolete: false,
    },
    OpInfo {
        name: "bs_get_utf16",
        arity: 5,
        spec: "LSUUD",
        obsolete: false,
    },
    OpInfo {
        name: "bs_skip_utf16",
        arity: 4,
        spec: "LSUU",
        obsolete: false,
    },
    OpInfo {
        name: "bs_get_utf32",
        arity: 5,
        spec: "LSUUD",
        obsolete: false,
    },
    OpInfo {
        name: "bs_skip_utf32",
        arity: 4,
        spec: "LSUU",
        obsolete: false,
    },
    OpInfo {
        name: "bs_utf8_size",
        arity: 3,
        spec: "LSD",
        obsolete: false,
    },
    OpInfo {
        name: "bs_put_utf8",
        arity: 3,
        spec: "LUS",
        obsolete: false,
    },
    OpInfo {
        name: "bs_utf16_size",
        arity: 3,
        spec: "LSD",
        obsolete: false,
    },
    OpInfo {
        name: "bs_put_utf16",
        arity: 3,
        spec: "LUS",
        obsolete: false,
    },
    OpInfo {
        name: "bs_put_utf32",
        arity: 3,
        spec: "LUS",
        obsolete: false,
    },
    OpInfo {
        name: "on_load",
        arity: 0,
        spec: "",
        obsolete: false,
    },
    OpInfo {
        name: "recv_mark",
        arity: 1,
        spec: "L",
        obsolete: true,
    },
    OpInfo {
        name: "recv_set",
        arity: 1,
        spec: "L",
        obsolete: true,
    },
    OpInfo {
        name: "gc_bif3",
        arity: 7,
        spec: "LUISSSD",
        obsolete: false,
    },
    OpInfo {
        name: "line",
        arity: 1,
        spec: "N",
        obsolete: false,
    },
    OpInfo {
        name: "put_map_assoc",
        arity: 5,
        spec: "LSDUl",
        obsolete: false,
    },
    OpInfo {
        name: "put_map_exact",
        arity: 5,
        spec: "LSDUl",
        obsolete: false,
    },
    OpInfo {
        name: "is_map",
        arity: 2,
        spec: "LS",
        obsolete: false,
    },
    OpInfo {
        name: "has_map_fields",
        arity: 3,
        spec: "LSl",
        obsolete: false,
    },
    OpInfo {
        name: "get_map_elements",
        arity: 3,
        spec: "LSl",
        obsolete: false,
    },
    OpInfo {
        name: "is_tagged_tuple",
        arity: 4,
        spec: "LSUA",
        obsolete: false,
    },
    OpInfo {
        name: "build_stacktrace",
        arity: 0,
        spec: "",
        obsolete: false,
    },
    OpInfo {
        name: "raw_raise",
        arity: 0,
        spec: "",
        obsolete: false,
    },
    OpInfo {
        name: "get_hd",
        arity: 2,
        spec: "SD",
        obsolete: false,
    },
    OpInfo {
        name: "get_tl",
        arity: 2,
        spec: "SD",
        obsolete: false,
    },
    OpInfo {
        name: "put_tuple2",
        arity: 2,
        spec: "Dl",
        obsolete: false,
    },
    OpInfo {
        name: "bs_get_tail",
        arity: 3,
        spec: "SDU",
        obsolete: false,
    },
    OpInfo {
        name: "bs_start_match3",
        arity: 4,
        spec: "LSUD",
        obsolete: false,
    },
    OpInfo {
        name: "bs_get_position",
        arity: 3,
        spec: "SDU",
        obsolete: false,
    },
    OpInfo {
        name: "bs_set_position",
        arity: 2,
        spec: "SS",
        obsolete: false,
    },
    OpInfo {
        name: "swap",
        arity: 2,
        spec: "DD",
        obsolete: false,
    },
    OpInfo {
        name: "bs_start_match4",
        arity: 4,
        spec: "BUSD",
        obsolete: false,
    },
    OpInfo {
        name: "make_fun3",
        arity: 3,
        spec: "TDl",
        obsolete: false,
    },
    OpInfo {
        name: "init_yregs",
        arity: 1,
        spec: "l",
        obsolete: false,
    },
    OpInfo {
        name: "recv_marker_bind",
        arity: 2,
        spec: "SS",
        obsolete: false,
    },
    OpInfo {
        name: "recv_marker_clear",
        arity: 1,
        spec: "S",
        obsolete: false,
    },
    OpInfo {
        name: "recv_marker_reserve",
        arity: 1,
        spec: "D",
        obsolete: false,
    },
    OpInfo {
        name: "recv_marker_use",
        arity: 1,
        spec: "S",
        obsolete: false,
    },
    OpInfo {
        name: "bs_create_bin",
        arity: 6,
        spec: "LMUUDl",
        obsolete: false,
    },
    OpInfo {
        name: "call_fun2",
        arity: 3,
        spec: "CUS",
        obsolete: false,
    },
    OpInfo {
        name: "nif_start",
        arity: 0,
        spec: "",
        obsolete: false,
    },
    OpInfo {
        name: "badrecord",
        arity: 1,
        spec: "S",
        obsolete: false,
    },
    OpInfo {
        name: "update_record",
        arity: 5,
        spec: "AUSDl",
        obsolete: false,
    },
    OpInfo {
        name: "bs_match",
        arity: 3,
        spec: "LSl",
        obsolete: false,
    },
    OpInfo {
        name: "executable_line",
        arity: 2,
        spec: "NU",
        obsolete: false,
    },
    OpInfo {
        name: "debug_line",
        arity: 4,
        spec: "*NUU",
        obsolete: false,
    },
    OpInfo {
        name: "bif3",
        arity: 6,
        spec: "LISSSD",
        obsolete: false,
    },
    OpInfo {
        name: "is_any_native_record",
        arity: 2,
        spec: "LS",
        obsolete: false,
    },
    OpInfo {
        name: "is_native_record",
        arity: 4,
        spec: "LSAA",
        obsolete: false,
    },
    OpInfo {
        name: "get_record_elements",
        arity: 3,
        spec: "LSl",
        obsolete: false,
    },
    OpInfo {
        name: "put_record",
        arity: 6,
        spec: "LSSDUl",
        obsolete: false,
    },
    OpInfo {
        name: "is_record_accessible",
        arity: 3,
        spec: "LSS",
        obsolete: false,
    },
    OpInfo {
        name: "get_record_field",
        arity: 5,
        spec: "LSSSD",
        obsolete: false,
    },
];

/// Look up the opcode info; `None` for opcode 0 or opcodes beyond OTP 29's table.
pub fn op_info(opcode: u32) -> Option<OpInfo> {
    if opcode == 0 || opcode > MAX_GENERIC_OPCODE {
        None
    } else {
        Some(OPCODES[opcode as usize])
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The validator indexes operands by spec position: every spec has one byte per operand
    /// (also proven in Lean: `BeamcProofs.Frontend.OPCODES_spec_len`).
    #[test]
    fn spec_length_matches_arity() {
        let mut i = 0;
        while i < OPCODES.len() {
            assert_eq!(
                OPCODES[i].spec.len(),
                OPCODES[i].arity as usize,
                "{}",
                OPCODES[i].name
            );
            i += 1;
        }
    }
}
