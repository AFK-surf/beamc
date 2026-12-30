//! Resumable term unfolding. Counting and copying visit the same term slots.
//! An unfinished copy is private storage. Cleanup only visits allocated
//! fragments and retained MSO entries, including when a slot is uninitialised.

use super::*;
use core::mem::MaybeUninit;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum CopyStep {
    Pending,
    Ready,
    Refused,
}

#[derive(Default)]
struct SlotScan {
    next: *mut u64,
    len: usize,
}

impl SlotScan {
    #[inline(always)]
    fn advance(&mut self, count: usize) -> *mut u64 {
        self.len -= count;
        // The caller scans only the initialized child slots in one object.
        self.next = unsafe { self.next.add(count) };
        self.next
    }

    /// Finds the next field requiring a copy, skipping runs of immediates and literals.
    #[inline(always)]
    fn next_copied(
        &mut self,
        literals: &LiteralSnapshot,
        budget: &mut usize,
    ) -> Option<(Eterm, *mut u64)> {
        let count = self.len.min(*budget);
        let words = unsafe { core::slice::from_raw_parts(self.next, count) };
        if let Some(index) = words.iter().position(|&word| literals.needs_copy(Eterm(word))) {
            let term = Eterm(words[index]);
            let dst = unsafe { self.advance(index + 1).sub(1) };
            *budget -= index;
            return Some((term, dst));
        }
        self.advance(count);
        *budget -= count;
        None
    }

}

/// The sizing pass keeps these frames across turns. Each block can be freed on its own.
struct CopyStack<T: Copy, const N: usize> {
    inline: [MaybeUninit<T>; N],
    len: usize,
    spill_len: usize,
    overflow: Option<Box<StackOverflow<T>>>,
    #[cfg(test)]
    allocated_blocks: usize,
}

/// Each overflow allocation is fixed size; neither growth nor reuse moves active frames.
const STACK_BLOCK_ITEMS: usize = 128;

struct StackBlock<T: Copy> {
    items: [MaybeUninit<T>; STACK_BLOCK_ITEMS],
    len: usize,
    next: Option<Box<Self>>,
}

struct StackOverflow<T: Copy> {
    active: Option<Box<StackBlock<T>>>,
    spare: Option<Box<StackBlock<T>>>,
}

impl<T: Copy> StackOverflow<T> {
    fn release_block(&mut self) -> bool {
        let from = if self.active.is_some() { &mut self.active } else { &mut self.spare };
        if let Some(mut block) = from.take() {
            *from = block.next.take();
            true
        } else {
            false
        }
    }
}

impl<T: Copy> Drop for StackOverflow<T> {
    fn drop(&mut self) {
        while self.release_block() {}
    }
}

impl<T: Copy, const N: usize> Default for CopyStack<T, N> {
    #[inline]
    fn default() -> Self {
        Self {
            inline: [const { MaybeUninit::uninit() }; N],
            len: 0,
            spill_len: 0,
            overflow: None,
            #[cfg(test)]
            allocated_blocks: 0,
        }
    }
}

impl<T: Copy, const N: usize> CopyStack<T, N> {
    #[inline]
    fn push(&mut self, frame: T) {
        if self.len < N {
            self.inline[self.len].write(frame);
            self.len += 1;
        } else {
            self.push_spill(frame);
        }
    }

    #[cold]
    fn push_spill(&mut self, frame: T) {
        let blocks = self.overflow.get_or_insert_with(|| Box::new(StackOverflow {
            active: None,
            spare: None,
        }));
        if blocks.active.as_ref().is_none_or(|block| block.len == STACK_BLOCK_ITEMS) {
            let mut block = if let Some(mut spare) = blocks.spare.take() {
                blocks.spare = spare.next.take();
                spare
            } else {
                #[cfg(test)]
                {
                    self.allocated_blocks += 1;
                }
                Box::new(StackBlock {
                    items: [const { MaybeUninit::uninit() }; STACK_BLOCK_ITEMS],
                    len: 0,
                    next: None,
                })
            };
            block.next = blocks.active.take();
            blocks.active = Some(block);
        }
        let block = blocks.active.as_mut().unwrap();
        block.items[block.len].write(frame);
        block.len += 1;
        self.spill_len += 1;
    }

    #[inline]
    fn pop(&mut self) -> Option<T> {
        if self.spill_len != 0 {
            Some(self.pop_spill())
        } else if self.len != 0 {
            self.len -= 1;
            Some(unsafe { self.inline[self.len].assume_init_read() })
        } else {
            None
        }
    }

    #[cold]
    fn pop_spill(&mut self) -> T {
        self.spill_len -= 1;
        let blocks = self.overflow.as_mut().unwrap();
        let block = blocks.active.as_mut().unwrap();
        block.len -= 1;
        let item = unsafe { block.items[block.len].assume_init_read() };
        if block.len == 0 {
            let mut empty = blocks.active.take().unwrap();
            blocks.active = empty.next.take();
            empty.next = blocks.spare.take();
            blocks.spare = Some(empty);
        }
        item
    }

    fn is_empty(&self) -> bool {
        self.len == 0 && self.spill_len == 0
    }

    /// Frees at most one overflow block. After the first release the stack
    /// must only be released, never read.
    fn release_block(&mut self) -> bool {
        self.overflow.as_mut().is_some_and(|blocks| blocks.release_block())
    }

    #[cfg(test)]
    fn allocated_blocks(&self) -> usize {
        self.allocated_blocks
    }
}

#[derive(Default)]
struct WalkCursor {
    root: Option<Eterm>,
    children: &'static [u64],
    stack: CopyStack<&'static [u64], 6>,
}

impl WalkCursor {
    #[inline(always)]
    fn descend(&mut self, children: &'static [u64]) {
        if !children.is_empty() {
            if !self.children.is_empty() {
                self.stack.push(self.children);
            }
            self.children = children;
        }
    }

    #[inline(always)]
    fn next_child(&mut self, literals: &LiteralSnapshot, budget: &mut usize) -> Option<Eterm> {
        loop {
            if self.children.is_empty() {
                self.children = self.stack.pop()?;
            }
            if *budget == 0 {
                return None;
            }
            let live = self.children.len().min(*budget);
            if let Some(index) = self.children[..live].iter().position(|&word| literals.needs_copy(Eterm(word))) {
                let term = Eterm(self.children[index]);
                self.children = &self.children[index + 1..];
                *budget -= index;
                return Some(term);
            }
            self.children = &self.children[live..];
            *budget -= live;
        }
    }

    fn exhausted(&self) -> bool {
        self.children.is_empty() && self.stack.is_empty()
    }
}

struct Object {
    src: *const u64,
    dst: *mut u64,
    header: Option<u64>,
    words: usize,
    written: usize,
}

impl Object {
    #[inline(always)]
    fn new(term: Eterm, dst: *mut u64) -> Self {
        if term.is_cons() {
            Self { src: term.cons_ptr(), dst, header: None, words: 2, written: 0 }
        } else {
            let header = term.header();
            Self {
                src: term.boxed_ptr(),
                dst,
                header: Some(header),
                words: 1 + header_arity(header),
                written: 0,
            }
        }
    }

    #[inline(always)]
    fn source_children(&self) -> &'static [u64] {
        let slots = self.header.map_or(0..2, |header| {
            let range = boxed_child_words(header);
            range.start + 1..range.end + 1
        });
        // The layout supplies a live slice of the source object; the caller keeps its
        // heap rooted and unchanged for the duration of the continuation.
        unsafe { core::slice::from_raw_parts(self.src.add(slots.start), slots.len()) }
    }

    #[inline(always)]
    fn write_whole(&self, budget: &mut usize) {
        debug_assert!(self.words <= *budget && self.written == 0);
        unsafe {
            if let Some(header) = self.header {
                copy_boxed_words(self.src, self.dst, header, self.words);
            } else {
                *self.dst = *self.src;
                *self.dst.add(1) = *self.src.add(1);
            }
        }
        *budget -= self.words;
    }

    #[cold]
    fn write_part(&mut self, budget: &mut usize) -> bool {
        let n = (self.words - self.written).min(*budget);
        // The source is stable and the destination is a separate reserved range.
        unsafe {
            let offset = self.written;
            core::ptr::copy_nonoverlapping(self.src.add(offset), self.dst.add(offset), n);
        }
        self.written += n;
        *budget -= n;
        self.written == self.words
    }
}

/// A copy of one rooted term, without preserving sharing. Both passes use the
/// same cursor. An ETS caller can also copy the outer tuple of a literal it needs
/// to mutate, leaving literal descendants shared.
pub(crate) struct TermCopy {
    root: Eterm,
    copy_literal_tuple: bool,
    literals: LiteralSnapshot,
    cursor: WalkCursor,
    words: usize,
    sizing: bool,
    remaining: usize,
    start: *mut u64,
    scan: *mut u64,
    scan_slots: SlotScan,
    references: usize,
    binary_words: usize,
    limit: usize,
    refused: bool,
    object: Option<Object>,
    output: OwnedTerm,
    cleanup: Option<FragmentCleanup>,
}

// The destination is exclusively owned, and the source stability rule of new also
// applies when passing the state to another scheduler. Neither cursor aliases a
// process heap that may be moved by GC while it is suspended.
unsafe impl Send for TermCopy {}

impl TermCopy {
    /// # Safety
    /// All source objects must stay live and unmoved until the copy finishes or
    /// is cancelled. A process caller keeps its parameters rooted in a trap
    /// and must not collect the source heap or run Erlang while it owns the cursor.
    pub(crate) unsafe fn new(root: Eterm, copy_literal_tuple: bool) -> Self {
        let fragment_limit = (u32::MAX as usize - MBUF_HDR_WORDS).min(REFUSED - 1);
        let limit = scope::running().map_or(fragment_limit, |scope| {
            (scope.limit().saturating_add(literal_bytes()) / size_of::<u64>()).min(fragment_limit)
        });
        Self {
            root,
            copy_literal_tuple,
            literals: LiteralSnapshot::capture(),
            cursor: WalkCursor { root: Some(root), ..WalkCursor::default() },
            words: 0,
            sizing: true,
            remaining: 0,
            start: core::ptr::null_mut(),
            scan: core::ptr::null_mut(),
            scan_slots: SlotScan::default(),
            references: 0,
            binary_words: 0,
            limit,
            refused: false,
            object: None,
            output: OwnedTerm { term: root, frag: HeapFrag::new() },
            cleanup: None,
        }
    }

    fn copies_root(&self, term: Eterm) -> bool {
        self.literals.needs_copy(term) || self.copy_literal_tuple && term.is_tuple()
    }

    #[inline]
    fn write_end(&self) -> *mut u64 {
        self.start.wrapping_add(self.words - self.remaining)
    }

    #[inline(always)]
    fn next_write(&mut self, budget: &mut usize) -> Option<(Eterm, *mut u64)> {
        while *budget != 0 {
            if self.scan_slots.len != 0 {
                if let Some(copied) = self.scan_slots.next_copied(&self.literals, budget) {
                    return Some(copied);
                }
            } else if self.scan == self.write_end() {
                break;
            } else {
                // A partial object is always finished before the scan reaches it.
                let (next, fields, len) = unsafe { copied_object_slots(self.scan) };
                self.scan = next;
                if len == 0 {
                    *budget -= 1;
                } else {
                    self.scan_slots = SlotScan { next: fields, len };
                }
            }
        }
        None
    }

    /// The flat-list loop of size_from and shallow cons copying, with an
    /// explicit bound. The first unresolved tail goes back on the same cursor.
    /// Either pass can run through consecutive cons cells at once.
    #[inline(always)]
    fn linear_cons<const WRITE: bool>(
        &mut self,
        mut term: Eterm,
        slot: *mut u64,
        budget: &mut usize,
    ) -> bool {
        if !term.is_cons() || WRITE && (self.scan_slots.len != 0 || self.scan != self.write_end()) {
            return false;
        }
        let work = if WRITE { 4 } else { 2 };
        let room = if WRITE { self.remaining } else { self.limit - self.words };
        let max_cells = (*budget / work).min(room / 2);
        if max_cells == 0 {
            return false;
        }
        let first = if WRITE {
            // SAFETY: prepare reserves exactly words writable slots for this private copy.
            unsafe { self.start.add(self.words - self.remaining) }
        } else {
            core::ptr::null_mut()
        };
        let mut dst = first;
        let mut tail = core::ptr::null();
        let mut cells = 0;
        // SAFETY: each iteration reads one known cons and writes at most two of the
        // reserved words. A non-null slot belongs to its already assigned parent.
        unsafe {
            while cells < max_cells {
                let src = term.cons_ptr();
                let head = Eterm(*src);
                if self.literals.needs_copy(head) {
                    break;
                }
                if WRITE {
                    dst.write(head.0);
                    // Link consecutive destination cells. Fix the final tail below
                    // before the destination scanner or a receiver can read it.
                    dst.add(1).write(Eterm::make_cons(dst.add(2)).0);
                    dst = dst.add(2);
                }
                tail = src.add(1);
                cells += 1;
                term = Eterm(*tail);
                if !term.is_cons() || self.literals.is_literal(term.ptr_addr()) {
                    break;
                }
            }
        }
        if cells == 0 {
            return false;
        }
        *budget -= cells * work;
        if WRITE {
            let copied = Eterm::make_cons(first);
            if slot.is_null() {
                self.output.term = copied;
            } else {
                unsafe { slot.write(copied.0) };
            }
            let tail = unsafe { dst.sub(1) };
            // Keep the as-yet-untranslated value for the next cursor visit.
            unsafe { tail.write(term.0) };
            self.remaining -= 2 * cells;
            self.scan = self.write_end();
            self.scan_slots = SlotScan { next: tail, len: 1 };
        } else {
            self.cursor.descend(unsafe { core::slice::from_raw_parts(tail, 1) });
            self.words += 2 * cells;
        }
        true
    }

    fn refuse(&mut self) -> CopyStep {
        self.refused = true;
        if let Some(scope) = scope::running().filter(|scope| !scope.is_root()) {
            scope.account().line().pass_limit();
        }
        CopyStep::Refused
    }

    #[inline(always)]
    fn count_object(&mut self, term: Eterm, budget: &mut usize) -> bool {
        if self.linear_cons::<false>(term, core::ptr::null_mut(), budget) {
            return true;
        }
        *budget -= 1;
        let object = Object::new(term, core::ptr::null_mut());
        if object.words > self.limit - self.words {
            return false;
        }
        self.words += object.words;
        if object.header.is_some_and(|header| is_offheap_subtag(header_subtag(header))) {
            self.references += 1;
            self.binary_words = self.binary_words.saturating_add(unsafe { offheap_binary_words(object.src) });
        }
        self.cursor.descend(object.source_children());
        true
    }

    /// Counts only. A caller that completes the count in its first slice can
    /// use the resulting size to follow its short-copy path.
    pub(crate) fn count(&mut self, budget: &mut usize) -> CopyStep {
        assert!(self.cleanup.is_none());
        if self.refused {
            return CopyStep::Refused;
        }
        if !self.sizing {
            return CopyStep::Ready;
        }
        if *budget == 0 {
            return CopyStep::Pending;
        }
        if let Some(root) = self.cursor.root.take() {
            if self.copies_root(root) {
                if !self.count_object(root, budget) {
                    return self.refuse();
                }
            } else {
                *budget -= 1;
            }
        }
        while *budget != 0 {
            let Some(term) = self.cursor.next_child(&self.literals, budget) else {
                if self.cursor.exhausted() {
                    self.sizing = false;
                    self.remaining = self.words;
                    self.cursor.root = Some(self.root);
                }
                break;
            };
            if !self.count_object(term, budget) {
                return self.refuse();
            }
        }
        if self.sizing { CopyStep::Pending } else { CopyStep::Ready }
    }

    #[cfg(test)]
    pub(crate) fn words(&self) -> usize {
        assert!(!self.sizing && !self.refused);
        self.words
    }

    #[cfg(test)]
    pub(crate) fn set_test_word_limit(&mut self, words: usize) {
        self.limit = words;
    }

    pub(crate) fn binary_words(&self) -> usize {
        self.binary_words
    }

    fn prepare(&mut self) -> bool {
        let frag = &mut self.output.frag;
        if self.words == 0 || !frag.is_empty() {
            return true;
        }
        let block = frag_block_words(self.words + MBUF_HDR_WORDS);
        let mso = if self.references > 1 {
            size_of::<Vec<*mut u64>>().saturating_add(self.references.saturating_mul(size_of::<*mut u64>()))
        } else {
            0
        };
        let bytes = block.saturating_mul(size_of::<u64>()).saturating_add(mso);
        if scope::running().is_some_and(|scope| scope.is_ending() || bytes > scope.room()) {
            return false;
        }
        if u32::try_from(block).is_err() {
            return false;
        }
        frag.tail = MbufHeader::allocate::<false>(self.words);
        // Counting gives the exact number of entries, so writing the copy never reallocates
        // and closes no gaps between objects.
        unsafe { (*frag.tail).mso = CompactFragMso::with_capacity(self.references) };
        // The fragment is private. Abort reads only the MSO, and every object is
        // written before finish can expose any of these slots.
        self.start = frag.alloc_words(self.words);
        self.scan = self.start;
        true
    }

    /// Advances the count and then the copy, using at most the supplied budget.
    /// Refusal leaves any partial fragment owned by the cursor, to be cleared
    /// with abort_step.
    pub(crate) fn step(&mut self, budget: &mut usize) -> CopyStep {
        let count = self.count(budget);
        if count != CopyStep::Ready {
            return count;
        }
        if *budget == 0 {
            return CopyStep::Pending;
        }
        if !self.prepare() {
            return self.refuse();
        }
        if let Some(mut object) = self.object.take() {
            if !object.write_part(budget) {
                self.object = Some(object);
                return CopyStep::Pending;
            }
            self.finish_object(&object);
        }
        if let Some(root) = self.cursor.root.take().filter(|_| self.remaining != 0) {
            if !self.write_object(root, core::ptr::null_mut(), budget) {
                return CopyStep::Pending;
            }
        }
        while *budget != 0 {
            if self.remaining == 0 {
                // Every field needing a copy accounts for at least one word in the
                // exact count. The rest of the scan contains only shareable fields.
                self.scan = self.write_end();
                self.scan_slots.len = 0;
                if self.cursor.stack.release_block() {
                    *budget -= 1;
                    continue;
                }
                return CopyStep::Ready;
            }
            let Some((term, slot)) = self.next_write(budget) else {
                debug_assert_eq!(*budget, 0);
                return CopyStep::Pending;
            };
            if !self.write_object(term, slot, budget) {
                return CopyStep::Pending;
            }
        }
        CopyStep::Pending
    }

    #[inline(always)]
    fn write_object(&mut self, term: Eterm, slot: *mut u64, budget: &mut usize) -> bool {
        if self.linear_cons::<true>(term, slot, budget) {
            return true;
        }
        *budget -= 1;
        let dst = unsafe { self.start.add(self.words - self.remaining) };
        let object = Object::new(term, dst);
        self.remaining -= object.words;
        let result = if object.header.is_some() { Eterm::make_boxed(dst) } else { Eterm::make_cons(dst) };
        if slot.is_null() {
            self.output.term = result;
        } else {
            unsafe { slot.write(result.0) };
        }
        if object.words > *budget {
            let mut object = object;
            object.write_part(budget);
            self.object = Some(object);
            return false;
        }
        object.write_whole(budget);
        self.finish_object(&object);
        true
    }

    #[inline]
    fn finish_object(&mut self, object: &Object) {
        if let Some(header) = object.header {
            // Only completed objects hold references recorded in the MSO.
            unsafe { retain_copied_offheap_with_header(&mut self.output.frag, object.dst, header) };
        }
    }

    /// Takes the completed output.
    pub(crate) fn finish(self) -> OwnedTerm {
        assert!(
            !self.sizing && !self.refused && self.cleanup.is_none()
                && self.remaining == 0 && self.object.is_none()
                && self.cursor.root.is_none() && self.cursor.exhausted()
                && self.scan_slots.len == 0 && self.scan == self.write_end()
        );
        self.output
    }

    /// Discards the private copy without reading the source or walking uninitialised terms.
    /// Retained references and allocated chunks are reclaimed a bounded piece at a time.
    pub(crate) fn abort_step(&mut self, budget: &mut usize, bytes_per_work: usize) -> bool {
        let cleanup = self.cleanup.get_or_insert_with(|| FragmentCleanup::new(core::mem::take(&mut self.output.frag)));
        while *budget != 0 && self.cursor.stack.release_block() {
            *budget -= 1;
        }
        cleanup.run(budget, bytes_per_work)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn cooperative_copy_resumes_inside_wide_objects() {
        let mut src = HeapFrag::new();
        let head = make_tuple(&mut src, &[Eterm::small(5); 193]);
        let root = make_cons(&mut src, head, Eterm::small(7));
        let mut copy = unsafe { TermCopy::new(root, false) };
        let mut slices = 0;
        loop {
            let mut budget = 7;
            let step = copy.step(&mut budget);
            slices += 1;
            if step == CopyStep::Ready {
                break;
            }
            assert_eq!(step, CopyStep::Pending);
            assert_eq!(budget, 0);
        }
        assert!(slices > 50);
        assert_eq!(copy.words(), copy_words(root).unwrap());
        let out = copy.finish();
        assert_ne!(out.term, root);
        drop(src);
        assert_eq!(out.term.tail(), Eterm::small(7));
        assert_eq!(out.term.head().tuple_elems(), &[Eterm::small(5); 193]);
    }

    #[test]
    fn cooperative_copy_abort_releases_only_retained_references() {
        let mut src = HeapFrag::new();
        let bin = make_binary(&mut src, &[42; 1024]);
        let reference = unsafe { offheap_of(bin.boxed_ptr()).cast::<RcBinary>() };
        let root = make_tuple(&mut src, &[bin; 500]);
        let mut copy = unsafe { TermCopy::new(root, false) };
        assert_eq!(copy.count(&mut 1), CopyStep::Pending);
        assert_eq!(copy.count(&mut 1_000), CopyStep::Ready);
        assert_eq!(copy.step(&mut 2_000), CopyStep::Pending);
        assert!(copy.output.frag.mso_len() > 1);
        assert!(copy.output.frag.mso_len() < 500);
        assert_eq!(unsafe { RcBinary::refcount(reference) }, 1 + copy.output.frag.mso_len());
        assert!(!copy.abort_step(&mut 1, 64));
        while !copy.abort_step(&mut 7, 64) {}
        assert_eq!(unsafe { RcBinary::refcount(reference) }, 1);
    }

    fn drive(root: Eterm, force_literal: bool) -> TermCopy {
        let mut copy = unsafe { TermCopy::new(root, force_literal) };
        let mut slice = 0;
        loop {
            let mut budget = 1 + slice % 113;
            match copy.step(&mut budget) {
                CopyStep::Ready => return copy,
                CopyStep::Pending => assert_eq!(budget, 0),
                CopyStep::Refused => panic!("valid copy refused"),
            }
            slice += 1;
        }
    }

    #[test]
    fn cooperative_copy_reuses_stack_blocks() {
        fn allocations(len: usize, depth: usize) -> usize {
            let mut src = HeapFrag::new();
            let mut elem = Eterm::TRUE;
            for _ in 0..depth {
                elem = make_tuple(&mut src, &[elem, Eterm::small(4)]);
            }
            let mut root = Eterm::NIL;
            for _ in 0..len {
                root = make_cons(&mut src, elem, root);
            }
            drive(root, false).cursor.stack.allocated_blocks()
        }
        assert_eq!(allocations(1_000, 1), 0);
        assert_eq!(allocations(100_000, 1), 0);
        assert_eq!(allocations(1, 270), 3);
        assert_eq!(allocations(63, 270), 3);
    }

    #[test]
    fn cooperative_copy_does_not_keep_chunk_gaps() {
        let mut src = HeapFrag::new();
        let wide = make_tuple(&mut src, &[Eterm::TRUE; 8192]);
        let medium = make_tuple(&mut src, &[Eterm::FALSE; 4126]);
        for items in [vec![wide; 32], [wide, medium, wide, Eterm::NIL].repeat(8)] {
            let root = make_list(&mut src, &items);
            let copy = drive(root, false).finish();
            let direct = OwnedTerm::copy_of(root);
            assert!(term::eq_exact(copy.term, direct.term));
            assert_eq!(copy.frag.used_words(), direct.frag.used_words());
            assert_eq!(copy.frag.allocated_bytes(), direct.frag.allocated_bytes());
        }
    }

    #[test]
    fn cooperative_copy_can_clone_only_the_root_literal_tuple() {
        static CHILD: [u64; 1] = [tuple_header(0)];
        register_literal_area(CHILD.as_ptr() as usize, size_of_val(&CHILD));
        let child = Eterm::make_boxed(CHILD.as_ptr());
        let literal = Box::leak(Box::new([tuple_header(1), child.0]));
        register_literal_area(literal.as_ptr() as usize, size_of_val(literal));
        let root = Eterm::make_boxed(literal.as_ptr());
        assert_eq!(drive(root, false).finish().term, root);
        let copy = drive(root, true).finish();
        assert_ne!(copy.term, root);
        assert_eq!(copy.frag.used_words(), 2);
        assert_eq!(copy.term.tuple_elems(), &[child]);
    }

    #[test]
    fn cooperative_copy_matches_the_direct_walk_for_all_boxed_layouts() {
        fn entry() {}
        static RESOURCE: std::sync::LazyLock<crate::nif::builtin::MagicRef<usize>> =
            std::sync::LazyLock::new(|| crate::nif::builtin::MagicRef::new("copy_cursor_test"));
        let mut src = HeapFrag::new();
        let key = crate::atom!("ok");
        let float = make_float(&mut src, 2.5);
        let positive = make_bignum(&mut src, false, &[8, 9]);
        let negative = make_bignum(&mut src, true, &[10, 11]);
        let big = make_binary(&mut src, &[0xb8; 1024]);
        let small = make_binary(&mut src, b"cursor");
        let sub = make_sub_binary(&mut src, big, 1, 81);
        let reference = make_ref(&mut src, 29, 1);
        let export = make_export(&mut src, key, key, 2);
        let fun_entry = crate::exports::fun_entry(entry as *const () as usize, 0, 1);
        let fun = make_fun(&mut src, fun_entry, &[float]);
        let resource = RESOURCE.make_in(&mut src, 42).unwrap();
        let empty_tuple = make_tuple(&mut src, &[]);
        let empty_map = crate::map::empty(&mut src);
        let map = crate::map::from_pairs(&mut src, &[(key, reference), (Eterm::small(5), big)]);
        let node = crate::atom!("nonode@nohost");
        let mut nif = crate::nif::heap::TermHeap::from_alloc(&mut src);
        let pid = Eterm(nif.ext_pid(node.0, 2, 3, 4));
        let port = Eterm(nif.ext_port(node.0, 5, 6));
        let ext_ref = Eterm(nif.ext_ref(node.0, 7, &[8, 9, 10]));
        let record = Eterm(nif.native_record(key.0, key.0, true, &[key.0], &[small.0]));
        let terms = [float, positive, negative, big, small, sub, reference, export, fun, resource,
                     empty_tuple, empty_map, map, pid, port, ext_ref, record];
        // Deterministically vary the shapes, tails and leaves. The depth crosses multiple
        // overflow blocks without depending on system entropy.
        let mut root = Eterm::NIL;
        let mut rng = 934_711u32;
        for i in 0..1536 {
            rng = rng.wrapping_mul(1_664_525).wrapping_add(1_013_904_223);
            let term = terms[rng as usize % terms.len()];
            root = if i % 4 == 0 {
                make_cons(&mut src, root, term)
            } else {
                make_tuple(&mut src, &[root, term])
            };
        }
        for root in terms.into_iter().chain([root]) {
            let copy = drive(root, false).finish();
            let direct = OwnedTerm::copy_of(root);
            assert!(term::eq_exact(copy.term, direct.term), "subtag {:?}", root.subtag());
            assert_eq!(copy_words(root).unwrap(), copy.frag.used_words());
            assert_eq!(copy.frag.used_words(), direct.frag.used_words());
            assert_eq!(copy.frag.mso_len(), direct.frag.mso_len());
        }
    }

}
