//! Direct Rust entry points for helpers that use native stack-switch thunks elsewhere.

pub use crate::wasm_stack::Stack;
pub use beamc_wasm_abi::BLOCK;

pub const STACK_RESERVE_DEFAULT: usize = 1 << 20;

pub fn alloc_stack(reserve: usize) -> Stack {
    Stack::new(reserve)
}

/// A Wasm stack is a chain of chunks in linear memory, not a reservation: there is no
/// reservation to refuse, and memory runs out later, as memory exhaustion.
pub fn try_alloc_stack(reserve: usize) -> Option<Stack> {
    Some(alloc_stack(reserve))
}

pub fn free_stack(stack: Stack) {
    drop(stack);
}

#[macro_export]
#[doc(hidden)]
macro_rules! os_thunk {
    ($(#[$meta:meta])* $name:ident => $imp:path; ($ctx:ident : $cty:ty $(, $arg:ident : $ty:ty)*)) => {
        $(#[$meta])*
        #[no_mangle]
        pub unsafe extern "C" fn $name($ctx: $cty, $($arg: $ty),*) -> u64 {
            $crate::wasm::check_block($ctx, || $imp($ctx, $($arg),*))
        }
    };
}

#[macro_export]
#[doc(hidden)]
macro_rules! gc_thunk {
    ($(#[$meta:meta])* $name:ident, $legacy:ident => $imp:path; ($($arg:ident : $ty:ty),*)) => {
        $crate::os_thunk!($(#[$meta])* $name => $imp; ($($arg : $ty),*));
        pub use $name as $legacy;
    };
}

#[macro_export]
#[doc(hidden)]
macro_rules! blocking_thunk {
    ($(#[$meta:meta])* $name:ident, $legacy:ident => $imp:path; ($ctx:ident : $cty:ty $(, $arg:ident : $ty:ty)*)
        $(; $kind:ident)?) => {
        $(#[$meta])*
        #[no_mangle]
        pub unsafe extern "C" fn $name($ctx: $cty, $($arg: $ty),*) -> u64 {
            extern "C" fn resume(
                ctx: *mut $crate::ProcessCtx, a: u64, b: u64, c: u64,
            ) -> u64 {
                let mut args = [a, b, c].into_iter();
                $(let $arg = args.next().unwrap() as $ty;)*
                $imp(ctx, $($arg),*)
            }
            let result = $crate::wasm::check_block($ctx, || $imp($ctx, $($arg),*));
            if result == $crate::asm_ctx::BLOCK {
                let mut args = [0; 3];
                for (slot, arg) in args.iter_mut().zip([$($arg as u64),*]) {
                    *slot = arg;
                }
                $crate::wasm::save_resume(
                    $ctx, resume, $name as *const () as usize, args,
                    $crate::blocking_thunk!(@resolver $($kind)?),
                );
            }
            result
        }
        pub use $name as $legacy;
    };
    (@resolver resolver) => { true };
    (@resolver) => { false };
}
