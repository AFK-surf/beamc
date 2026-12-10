use std::alloc::{GlobalAlloc, Layout, System};

pub(crate) fn alloc_block(layout: Layout, mapped: bool) -> *mut u64 {
    let ptr = try_alloc_block(layout, mapped);
    if ptr.is_null() {
        crate::fatal::out_of_memory(layout.size());
    }
    ptr
}

/// [`alloc_block`] that returns null when linear memory cannot grow far enough: the system
/// allocator itself, as the global allocator would end the instance instead.
pub(crate) fn try_alloc_block(layout: Layout, _mapped: bool) -> *mut u64 {
    // SAFETY: the caller supplies a nonzero layout.
    unsafe { System.alloc(layout) }.cast()
}

pub(crate) unsafe fn free_block(ptr: *mut u64, layout: Layout, _mapped: bool) {
    System.dealloc(ptr.cast(), layout);
}

pub(crate) unsafe fn shrink_block(_ptr: *mut u64, _old_bytes: usize, _new_bytes: usize) -> bool {
    false
}
