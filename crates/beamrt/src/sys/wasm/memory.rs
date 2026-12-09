use std::alloc::{alloc, dealloc, handle_alloc_error, Layout};

pub(crate) fn alloc_block(layout: Layout, _mapped: bool) -> *mut u64 {
    let ptr = unsafe { alloc(layout) };
    if ptr.is_null() {
        handle_alloc_error(layout);
    }
    ptr.cast()
}

pub(crate) unsafe fn free_block(ptr: *mut u64, layout: Layout, _mapped: bool) {
    dealloc(ptr.cast(), layout);
}

pub(crate) unsafe fn shrink_block(_ptr: *mut u64, _old_bytes: usize, _new_bytes: usize) -> bool {
    false
}
