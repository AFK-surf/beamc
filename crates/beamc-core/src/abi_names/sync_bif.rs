//! Narrow, statically known BIFs eligible for direct calls on bounded inputs.

/// Extra modes of the existing MFA entry point. Dynamic calls pass a plain arity.
pub const CALL_SYNC_BIF_BIT: u8 = 62;
pub const CALL_SYNC_BIF_FALLBACK_BIT: u8 = 63;
pub const CALL_SYNC_BIF: u64 = 1 << CALL_SYNC_BIF_BIT;
pub const CALL_SYNC_BIF_FALLBACK: u64 = 1 << CALL_SYNC_BIF_FALLBACK_BIT;

/// A pointer in the assembler-visible Process extension to the NIF override mask.
/// It occupies the existing alignment word before the callee-saved registers.
pub const NIF_OVERRIDE_MASK_PTR: i32 = crate::abi::CTX_SIZE_BYTES as i32 + 5 * 8;

macro_rules! sync_bifs {
    ($($id:ident = $n:literal, $module:literal, $name:literal, $arity:literal;)*) => {
        #[derive(Clone, Copy, Debug, PartialEq, Eq)]
        #[repr(u8)]
        pub enum SyncBif {
            $($id = $n,)*
        }

        impl SyncBif {
            pub const COUNT: usize = [$(Self::$id),*].len();

            pub fn of(module: &str, name: &str, arity: usize) -> Option<Self> {
                match (module, name, arity) {
                    $(($module, $name, $arity) => Some(Self::$id),)*
                    _ => None,
                }
            }

            pub fn from_id(id: u8) -> Option<Self> {
                match id {
                    $($n => Some(Self::$id),)*
                    _ => None,
                }
            }

            pub const fn arity(self) -> usize {
                match self {
                    $(Self::$id => $arity,)*
                }
            }

            pub const fn mask(self) -> u64 {
                1 << self as u8
            }
        }

        const _: () = {
            assert!(SyncBif::COUNT <= 64);
            $(assert!($n < SyncBif::COUNT);)*
        };
    };
}

sync_bifs! {
    MapSize = 0, "erlang", "map_size", 1;
    BinaryPart = 1, "erlang", "binary_part", 3;
    IntegerToBinary = 2, "erlang", "integer_to_binary", 1;
    BinaryToInteger = 3, "erlang", "binary_to_integer", 1;
    MapsFromList = 4, "maps", "from_list", 1;
    MapsMerge = 5, "maps", "merge", 2;
}
