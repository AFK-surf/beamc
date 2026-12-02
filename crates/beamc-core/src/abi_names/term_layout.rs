//! Boxed payload locations shared by the runtime and the instruction selector.

// Word indices include the header.
pub const SUB_BIN_SIZE: usize = 1;
pub const SUB_BIN_OFFSET: usize = 2;
pub const SUB_BIN_ORIG: usize = 3;
pub const SUB_BIN_WORDS: usize = SUB_BIN_ORIG + 1;
pub const MATCH_CTX_FLAG_BIT: u8 = 62;
pub const MATCH_CTX_FLAG: u64 = 1 << MATCH_CTX_FLAG_BIT;

pub const HEAP_BIN_DATA: usize = 2;
pub const REFC_BIN_BLOB: usize = 2;
pub const RC_BINARY_DATA_OFFSET: i32 = 32;

pub const LOCAL_FUN_ENTRY: usize = 1;
pub const FUN_ENTRY_ARITY_OFFSET: i32 = 24;

pub const MAP_META: usize = 1;
pub const MAP_ROOT_SIZE: usize = 2;
pub const MAP_KIND_SHIFT: u8 = 2;
pub const MAP_KIND_MASK: i64 = (1 << MAP_KIND_SHIFT) - 1;
pub const MAP_KIND_FLAT: i64 = 0;
pub const MAP_KIND_ROOT: i64 = 2;
