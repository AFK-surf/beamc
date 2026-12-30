//! Eight-byte slots shared with compiled code. On 32-bit targets the upper
//! word is part of the data so a full-width load never reads padding.

#[cfg(target_pointer_width = "64")]
pub type AbiSlot<T> = T;

#[cfg(target_pointer_width = "32")]
#[repr(C, align(8))]
#[derive(Clone, Copy, Debug)]
pub struct AbiSlot<T> {
    low: T,
    high: u32,
}

pub type AbiPtr<T> = AbiSlot<*mut T>;
pub type AbiUsize = AbiSlot<usize>;

#[inline(always)]
pub const fn pack<T>(value: T) -> AbiSlot<T> {
    const { assert!(size_of::<T>() == size_of::<usize>()) };
    #[cfg(target_pointer_width = "64")]
    {
        value
    }
    #[cfg(target_pointer_width = "32")]
    {
        AbiSlot {
            low: value,
            high: 0,
        }
    }
}

#[inline(always)]
pub const fn as_ref<T>(value: &AbiSlot<T>) -> &T {
    #[cfg(target_pointer_width = "64")]
    {
        value
    }
    #[cfg(target_pointer_width = "32")]
    {
        &value.low
    }
}

#[inline(always)]
pub const fn unpack<T: Copy>(value: &AbiSlot<T>) -> T {
    *as_ref(value)
}

const _: () = {
    assert!(cfg!(target_endian = "little"));
    assert!(size_of::<AbiUsize>() == 8);
    assert!(size_of::<AbiPtr<u8>>() == 8);
    #[cfg(target_pointer_width = "32")]
    {
        assert!(core::mem::offset_of!(AbiUsize, high) == 4);
        assert!(core::mem::offset_of!(AbiPtr<u8>, high) == 4);
    }
};

/// Keeps the native field types unchanged while giving portable callers an
/// accessor that unwraps or initializes the slot on targets that need it.
macro_rules! accessors {
    ($($(#[$attr:meta])* $field:ident, $setter:ident: $ty:ty);+ $(;)?) => {
        $(
            $(#[$attr])*
            #[inline(always)]
            pub(crate) fn $field(&self) -> $ty {
                $crate::abi_slot::unpack(&self.$field)
            }

            $(#[$attr])*
            #[inline(always)]
            pub(crate) fn $setter(&mut self, value: $ty) {
                self.$field = $crate::abi_slot::pack(value);
            }
        )+
    };
}

pub(crate) use accessors;
