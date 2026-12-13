//! Cross-crate symbols and register operands for compiled runtime calls.

/// Enumerates the compact BEAM-stack entry symbols and their runtime helpers.
#[macro_export]
macro_rules! native_thunks {
    ($define:ident) => {
        $define! {
            GrowStack => beamrt_grow_stack_thunk;
            Yield => beamrt_yield_thunk, exports::beamrt_yield;
            GcAlloc => beamrt_gc_alloc_thunk, exports::beamrt_gc_alloc;
            Raise => beamrt_raise_thunk, exports::beamrt_raise;
            ApplyMfa => beamrt_apply_mfa_thunk, bif_fast::apply_mfa;
            Send => beamrt_send_thunk, exports::beamrt_send;
            RecvPeek => beamrt_recv_peek_thunk, exports::beamrt_recv_peek;
            RecvWait => beamrt_recv_wait_thunk, exports::beamrt_recv_wait;
            RecvRemove => beamrt_recv_remove_thunk, exports::beamrt_recv_remove;
            BifAdd => beamrt_bif_add_thunk, exports::beamrt_bif_add;
            BifSub => beamrt_bif_sub_thunk, exports::beamrt_bif_sub;
            BifMul => beamrt_bif_mul_thunk, exports::beamrt_bif_mul;
            BifDiv => beamrt_bif_int_div_thunk, exports::beamrt_bif_int_div;
            BifRem => beamrt_bif_rem_thunk, exports::beamrt_bif_rem;
            BifCmp => beamrt_bif_cmp_thunk, exports::beamrt_bif_cmp;
            ApplyFun => beamrt_apply_fun_thunk, exports::beamrt_apply_fun;
            MakeFun => beamrt_make_fun_thunk, exports::beamrt_make_fun;
            Prim => beamrt_prim_thunk, prim::beamrt_prim;
            BsStartMatch => beamrt_bs_start_match_thunk, exports::beamrt_bs_start_match;
            BsMatch => beamrt_bs_match_thunk, exports::beamrt_bs_match;
            @native
            CallBifDirect => beamrt_call_bif_direct, bif_fast::call_direct;
            ApplyMfaPacked => beamrt_apply_mfa_packed_thunk, bif_fast::apply_mfa_packed;
            RecvNext => beamrt_recv_next_thunk, exports::beamrt_recv_next;
            FlatMapPut1 => beamrt_flatmap_put1_thunk, map::flatmap_put1_thunk;
            FlatMapGet1 => beamrt_flatmap_get1_thunk, map::flatmap_get1_thunk;
        }
    };
}

macro_rules! native_thunk_ids {
    ($grow:ident => $grow_name:ident; $($rt:ident => $name:ident, $module:ident::$helper:ident;)*
        @native $($native:ident => $native_name:ident, $native_module:ident::$native_helper:ident;)*) => {
        #[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
        pub(crate) enum NativeThunk {
            $grow,
            $($rt,)*
            $($native,)*
        }

        impl NativeThunk {
            const ALL: &'static [Self] =
                &[Self::$grow, $(Self::$rt,)* $(Self::$native,)*];
            /// The first reserved function id: compiled functions take the ids below it.
            pub(crate) const FIRST_FUNC_ID: u32 = u32::MAX - (Self::ALL.len() as u32 - 1);

            pub(crate) fn from_index(idx: u8) -> Option<Self> {
                Self::ALL.get(idx as usize).copied()
            }

            pub(crate) fn from_rt(sym: crate::mach::RtSym) -> Self {
                match sym {
                    crate::mach::RtSym::$grow => Self::$grow,
                    $(crate::mach::RtSym::$rt => Self::$rt,)*
                }
            }

            /// Reserved call ids are translated to external relocations by the
            /// production encoder. The extracted `RtSym` stays fixed.
            pub(crate) fn func_id(self) -> u32 {
                Self::FIRST_FUNC_ID + self as u32
            }

            pub(crate) fn is_reserved(func: u32) -> bool {
                func >= Self::FIRST_FUNC_ID
            }

            pub(crate) fn func_symbol(func: u32) -> Option<&'static str> {
                if func < Self::FIRST_FUNC_ID {
                    return None;
                }
                // Written out per thunk (no slice of names) for the Aeneas extraction.
                let index = func - Self::FIRST_FUNC_ID;
                let mut i: u32 = 0;
                if index == i {
                    return Some(stringify!($grow_name));
                }
                $(
                    i += 1;
                    if index == i {
                        return Some(stringify!($name));
                    }
                )*
                $(
                    i += 1;
                    if index == i {
                        return Some(stringify!($native_name));
                    }
                )*
                None
            }
        }
    };
}
native_thunks!(native_thunk_ids);

/// Resolves a reserved `CallFunc` id to its native runtime thunk symbol name.
pub fn native_thunk_symbol(func: u32) -> Option<&'static str> {
    NativeThunk::func_symbol(func)
}

/// Frame size in the x86-64 prologue's scratch register.
pub const X86_GROW_FRAME: u8 = 10;
/// Frame size and incoming link register in available AArch64 prologue scratch registers.
pub const A64_GROW_FRAME: u8 = 9;
pub const A64_GROW_LINK: u8 = 10;

/// Sentinels returned by `beamrt_flatmap_{put1,get1}_thunk` (primary tag `0x0`,
/// reserved for headers, so no valid Erlang term can collide with them):
/// - `FLATMAP_SLOW` (`0`): fall back to the runtime slow path (also enables `cbz` on AArch64).
/// - `FLATMAP_GET_MISS` (`4`): definite key miss in a flat map.
pub const FLATMAP_SLOW: u64 = 0;
pub const FLATMAP_GET_MISS: u64 = 4;
/// Canonical boxed header subtag for maps, re-exported for process-stack flat-map thunks.
pub const FLATMAP_HDR_SUBTAG: i32 = crate::abi::HDR_MAP as i32;
/// Canonical boxed header subtag for local fun closures, re-exported for process-stack `MakeFun`.
pub const FUN_HDR_SUBTAG: i32 = crate::abi::HDR_FUN as i32;
/// Maximum stack frame size (bytes) for which a provably leaf / tail-only function
/// (no non-tail BEAM calls) may omit its prologue `GrowStack` check, relying on the
/// runtime's `STACK_GUARD` margin above `STACK_LOW_WATER`.
pub const LEAF_MAX_FRAME_NO_GROW: u32 = 512;

/// `NativeThunk::func_symbol` as an owned name (no `'static` borrow in extracted callers).
// A `match`, not `.map(String::from)`: Aeneas does not take a function item as a value.
#[allow(clippy::manual_map)]
pub(crate) fn thunk_symbol(func: u32) -> Option<alloc::string::String> {
    match NativeThunk::func_symbol(func) {
        Some(name) => Some(alloc::string::String::from(name)),
        None => None,
    }
}

#[cfg(test)]
mod tests {
    use super::NativeThunk;

    /// The thunk names in declaration order, from the same list `native_thunk_ids` expands.
    macro_rules! thunk_names {
        ($grow:ident => $grow_name:ident; $($rt:ident => $name:ident, $module:ident::$helper:ident;)*
            @native $($native:ident => $native_name:ident, $native_module:ident::$native_helper:ident;)*) => {
            [stringify!($grow_name), $(stringify!($name),)* $(stringify!($native_name),)*]
        };
    }

    /// `func_symbol` (one `if` per thunk) names each reserved id as the declaration order says,
    /// and nothing outside the reserved range.
    #[test]
    fn func_symbol_follows_the_declaration_order() {
        let names = crate::native_thunks!(thunk_names);
        assert_eq!(names.len(), NativeThunk::ALL.len());
        let mut i = 0;
        while i < names.len() {
            let thunk = NativeThunk::ALL[i];
            assert_eq!(thunk.func_id(), NativeThunk::FIRST_FUNC_ID + i as u32);
            assert_eq!(NativeThunk::func_symbol(thunk.func_id()), Some(names[i]));
            i += 1;
        }
        assert_eq!(NativeThunk::func_symbol(NativeThunk::FIRST_FUNC_ID - 1), None);
        assert_eq!(NativeThunk::func_symbol(0), None);
    }
}
