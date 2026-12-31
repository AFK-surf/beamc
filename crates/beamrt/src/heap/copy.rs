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

struct WalkCursor {
    next: Eterm,
    siblings: &'static [u64],
    stack: CopyStack<SizeFrame, 6>,
}

/// Skips groups of shareable immediate fields in one bounded source range.
#[inline(never)]
fn skip_immediate_prefix(words: &[u64], budget: usize) -> usize {
    const _: () = assert!(abi::TAG_PRIMARY_IMMED == abi::TAG_PRIMARY_MASK);
    let visible = words.len().min(budget);
    let mut rest = &words[..visible];
    while let Some((&[a, b, c, d], next)) = rest.split_first_chunk::<4>() {
        if !Eterm(a & b & c & d).is_immed() {
            break;
        }
        rest = next;
    }
    visible - rest.len()
}

/// Whether nothing in the small object at `copy` is to be copied: a pair or a short tuple of immediates.
///
/// # Safety
/// The object has been copied as it was.
#[inline(always)]
unsafe fn is_leaf(copy: *const u64, cons: bool) -> bool {
    const ONE: u64 = tuple_header(1);
    const TWO: u64 = tuple_header(2);
    const THREE: u64 = tuple_header(3);
    const FOUR: u64 = tuple_header(4);
    // SAFETY: the words read are the object's.
    unsafe {
        let word = |n| *copy.add(n);
        // Words with the tag of an immediate have it together too, and no others.
        let all = match word(0) {
            first if cons => first & word(1),
            ONE => word(1),
            TWO => word(1) & word(2),
            THREE => word(1) & word(2) & word(3),
            FOUR => word(1) & word(2) & word(3) & word(4),
            _ => return false,
        };
        Eterm(all).is_immed()
    }
}

/// Maximal scan span and maximal inline destination write. Ordinary objects
/// are visited in the destination itself. A wide object can span many turns.
const WRITE_SEGMENT: usize = 256;

#[derive(Default)]
struct WriteCursor {
    scan: *mut u64,
    cur: *mut u64,
    end: *mut u64,
    children: Option<ScanChildren>,
    payload: Option<WritePayload>,
}

struct ScanChildren {
    next: *mut u64,
    end: *mut u64,
    object_end: *mut u64,
    /// All that has been written behind the object are copies of its fields, with nothing in them
    /// to copy: they need no scan.
    leaves: bool,
}

struct WritePayload {
    src: *const u64,
    dest: *mut u64,
    left: usize,
    object: Eterm,
}

impl WriteCursor {
    /// Rewrites the fields of complete destination objects. A section has one
    /// scan boundary and one allocation boundary, with space for each word
    /// charged by either pointer. The frontier can move as children are copied.
    #[inline]
    fn segment<const MSO: bool>(
        &mut self,
        budget: &mut usize,
        literals: &LiteralSnapshot,
        frag: &mut HeapFrag,
    ) {
        let start = self.scan;
        let first = self.cur;
        let mut scan = start;
        let mut cur = first;
        // SAFETY: there can be at most one new object per scanned word.
        // Reserve enough for all those objects to be inline. The cold box
        // path checks any words beyond that reservation before it writes.
        // The budget reserves the scan span as well as the destination words.
        unsafe {
            let available = self.end.offset_from(cur) as usize;
            let range = WRITE_SEGMENT
                .min(self.end.offset_from(scan) as usize)
                .min(available / INLINE_BOXED_WORDS)
                .min(*budget / (INLINE_BOXED_WORDS + 1));
            let stop = scan.add(range);
            let allowance = available.min(*budget - range);
            let mut extra = allowance - range * INLINE_BOXED_WORDS;
            'objects: while scan < stop && scan < cur {
                let (next, fields, count) = copied_object_slots(scan);
                if next > stop {
                    break;
                }
                let end = fields.add(count);
                let at = Self::relocate::<MSO>(fields, end, &mut cur, &mut extra, literals, frag);
                if at != end {
                    scan = at;
                    self.children = Some(ScanChildren { next: at, end, object_end: next, leaves: false });
                    break 'objects;
                }
                scan = next;
            }
            let written = cur.offset_from(first) as usize;
            let reserved = allowance - extra;
            debug_assert!(written <= reserved);
            debug_assert!(reserved - written <= WRITE_SEGMENT * INLINE_BOXED_WORDS);
            *budget -= scan.offset_from(start) as usize + written;
        }
        self.scan = scan;
        self.cur = cur;
    }

    /// [`Self::segment`] for the next fields of one wide object; whether it got on.
    fn fields<const MSO: bool>(&mut self, budget: &mut usize, literals: &LiteralSnapshot, frag: &mut HeapFrag) -> bool {
        let first = self.cur;
        let children = self.children.get_or_insert_with(|| {
            // SAFETY: the scan is at an initialized object.
            let (object_end, fields, count) = unsafe { copied_object_slots(self.scan) };
            self.scan = fields;
            ScanChildren { next: fields, end: unsafe { fields.add(count) }, object_end, leaves: object_end == first }
        });
        let start = children.next;
        if self.scan != start {
            return false;
        }
        let (mut at, mut cur) = (start, first);
        // SAFETY: as in `segment`.
        unsafe {
            let available = self.end.offset_from(cur) as usize;
            let range = WRITE_SEGMENT
                .min(children.end.offset_from(start) as usize)
                .min(available / INLINE_BOXED_WORDS)
                .min(*budget / (INLINE_BOXED_WORDS + 1));
            let mut extra = available.min(*budget - range) - range * INLINE_BOXED_WORDS;
            let stop = start.add(range);
            while at != stop {
                let child = Eterm(*at);
                if !child.is_immed() && literals.needs_copy(child) {
                    let copy = cur;
                    if !Self::shallow::<MSO>(child, &mut *at, &mut cur, &mut extra, frag) {
                        break;
                    }
                    children.leaves = children.leaves && is_leaf(copy, child.is_cons());
                }
                at = at.add(1);
            }
            *budget -= at.offset_from(start) as usize + cur.offset_from(first) as usize;
        }
        (children.next, self.scan, self.cur) = (at, at, cur);
        if at == children.end && children.leaves {
            (self.scan, self.children) = (cur, None);
        }
        at != start
    }

    /// Copies what the fields from `at` to `end` refer to; where it had to stop.
    #[inline(always)]
    unsafe fn relocate<const MSO: bool>(
        mut at: *mut u64,
        end: *mut u64,
        cur: &mut *mut u64,
        extra: &mut usize,
        literals: &LiteralSnapshot,
        frag: &mut HeapFrag,
    ) -> *mut u64 {
        // SAFETY: the caller has the fields, and room for a small object for each.
        unsafe {
            while at != end {
                let child = Eterm(*at);
                if !child.is_immed() && literals.needs_copy(child)
                    && !Self::shallow::<MSO>(child, &mut *at, cur, extra, frag)
                {
                    break;
                }
                at = at.add(1);
            }
        }
        at
    }

    /// A single cons at the frontier can carry a run of shareable heads.
    /// Leave its last copied cell for the ordinary scan to fix the tail.
    #[inline]
    fn flat_spine(&mut self, budget: &mut usize, literals: &LiteralSnapshot) -> bool {
        let scan = self.scan;
        let first = self.cur;
        // SAFETY: the section begins at an initialized object. A two-word
        // frontier with no header is one cons. Each appended cell is within
        // the reserved range, and the final tail is initialized before return.
        unsafe {
            if first.offset_from(scan) != 2 || is_header_word(*scan)
                || literals.needs_copy(Eterm(*scan))
            {
                return false;
            }
            let max = (*budget / 4).min(WRITE_SEGMENT / 2).min(self.end.offset_from(first) as usize / 2);
            let stop = first.add(2 * max);
            let mut dest = first;
            let mut tail = Eterm(*scan.add(1));
            while dest < stop && tail.is_cons() && !literals.is_literal(tail.ptr_addr()) {
                let head = tail.head();
                if literals.needs_copy(head) {
                    break;
                }
                *dest = head.0;
                *dest.add(1) = Eterm::make_cons(dest.add(2)).0;
                dest = dest.add(2);
                tail = tail.tail();
            }
            if dest == first {
                return false;
            }
            *scan.add(1) = Eterm::make_cons(first).0;
            *dest.sub(1) = tail.0;
            self.scan = dest.sub(2);
            self.cur = dest;
            *budget -= 2 * dest.offset_from(first) as usize;
        }
        true
    }

    /// A complete shallow copy inside the current section's allowance.
    #[inline(always)]
    unsafe fn shallow<const MSO: bool>(
        term: Eterm,
        slot: &mut u64,
        cur: &mut *mut u64,
        extra: &mut usize,
        frag: &mut HeapFrag,
    ) -> bool {
        let dest = *cur;
        if term.is_cons() {
            let src = term.cons_ptr();
            unsafe {
                *dest = *src;
                *dest.add(1) = *src.add(1);
                *cur = dest.add(2);
            }
            *slot = Eterm::make_cons(dest).0;
        } else {
            let src = term.boxed_ptr();
            let header = unsafe { *src };
            let words = 1 + header_arity(header);
            unsafe {
                if words > INLINE_BOXED_WORDS {
                    if !Self::copy_boxed_in_segment(src, dest, header, words, extra) {
                        return false;
                    }
                } else {
                    copy_boxed_words(src, dest, header, words);
                }
                if MSO {
                    retain_copied_offheap_with_header(frag, dest, header);
                }
                *cur = dest.add(words);
            }
            *slot = Eterm::make_boxed(dest).0;
        }
        true
    }

    #[cold]
    #[inline(never)]
    unsafe fn copy_boxed_in_segment(
        src: *const u64,
        dest: *mut u64,
        header: u64,
        words: usize,
        extra: &mut usize,
    ) -> bool {
        let additional = words - INLINE_BOXED_WORDS;
        if words > WRITE_SEGMENT || additional > *extra {
            return false;
        }
        *extra -= additional;
        unsafe {
            *dest = header;
            copy_words_bulk(src.add(1), dest.add(1), words - 1);
        }
        true
    }

    /// Starts a copy at the root or at a child that did not fit in a section.
    /// The scanner does not visit this object until its payload is initialized.
    #[cold]
    fn start(&mut self, term: Eterm, frag: &mut HeapFrag, budget: &mut usize) -> Eterm {
        let dest = self.cur;
        let (src, words, object) = if term.is_cons() {
            (term.cons_ptr(), 2, Eterm::make_cons(dest))
        } else {
            (term.boxed_ptr(), 1 + header_arity(term.header()), Eterm::make_boxed(dest))
        };
        assert!(words <= unsafe { self.end.offset_from(dest) as usize }, "copy_term size mismatch");
        self.payload = Some(WritePayload { src, dest, left: words, object });
        self.write_payload(frag, budget);
        object
    }

    #[cold]
    fn write_payload(&mut self, frag: &mut HeapFrag, budget: &mut usize) {
        let Some(payload) = &mut self.payload else { return };
        let len = payload.left.min(*budget).min(WRITE_SEGMENT);
        // SAFETY: start checked this object's allocation. The source is live
        // and the destination is disjoint and still private to this copy.
        unsafe {
            core::ptr::copy_nonoverlapping(payload.src, self.cur, len);
            self.cur = self.cur.add(len);
            payload.src = payload.src.add(len);
        }
        payload.left -= len;
        *budget -= len;
        if payload.left == 0 {
            if payload.object.is_boxed() {
                unsafe { retain_copied_offheap(frag, payload.dest) };
            }
            self.payload = None;
        }
    }

    /// Scans part of an object that crossed the section or turn boundary.
    /// Only the layout's child range is read, even for wide binary payloads.
    #[cold]
    fn scan_object(&mut self, budget: &mut usize, literals: &LiteralSnapshot, frag: &mut HeapFrag) {
        let mut children = self.children.take().unwrap_or_else(|| {
            let (object_end, fields, count) = unsafe { copied_object_slots(self.scan) };
            ScanChildren { next: fields, end: unsafe { fields.add(count) }, object_end, leaves: false }
        });
        // SAFETY: all pointers come from the layout of this initialized object.
        unsafe {
            if self.scan < children.next {
                let skip = (*budget).min(children.next.offset_from(self.scan) as usize);
                self.scan = self.scan.add(skip);
                *budget -= skip;
            }
            while *budget != 0 && children.next < children.end {
                let slot = children.next;
                children.next = slot.add(1);
                self.scan = children.next;
                *budget -= 1;
                let child = Eterm(*slot);
                if !child.is_immed() && literals.needs_copy(child) {
                    children.leaves = false;
                    *slot = self.start(child, frag, budget).0;
                    if self.payload.is_some() {
                        break;
                    }
                }
            }
            if children.next == children.end {
                let skip = (*budget).min(children.object_end.offset_from(self.scan) as usize);
                self.scan = self.scan.add(skip);
                *budget -= skip;
            }
        }
        if self.scan != children.object_end {
            self.children = Some(children);
        }
    }
}

/// A copy of one rooted term, without preserving sharing. Both passes use the
/// same object layouts. An ETS caller can also copy the outer tuple of a literal it needs
/// to mutate, leaving literal descendants shared.
pub(crate) struct TermCopy {
    root: Eterm,
    copy_literal_tuple: bool,
    literals: LiteralSnapshot,
    cursor: WalkCursor,
    words: usize,
    sizing: bool,
    write: WriteCursor,
    references: usize,
    binary_words: usize,
    limit: usize,
    refuse_scope: bool,
    refused: bool,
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
            cursor: WalkCursor { next: root, siblings: &[], stack: CopyStack::default() },
            words: 0,
            sizing: true,
            write: WriteCursor::default(),
            references: 0,
            binary_words: 0,
            limit,
            refuse_scope: true,
            refused: false,
            output: OwnedTerm { term: root, frag: HeapFrag::new() },
            cleanup: None,
        }
    }

    /// Counts against a caller's bound without allocating a copy or ending the scope.
    ///
    /// # Safety
    /// The term must stay live and unmoved until counting ends, as in [`Self::new`].
    pub(crate) unsafe fn for_count(root: Eterm, limit: usize) -> Self {
        let mut copy = unsafe { Self::new(root, false) };
        copy.limit = limit.min(REFUSED - 1);
        copy.refuse_scope = false;
        copy
    }

    fn refuse(&mut self) -> CopyStep {
        self.refused = true;
        if let Some(scope) = scope::running().filter(|scope| self.refuse_scope && !scope.is_root()) {
            scope.account().line().pass_limit();
        }
        CopyStep::Refused
    }

    /// Counts only. A caller that completes the count in its first slice can
    /// use the resulting size to follow its short-copy path.
    #[inline(never)]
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

        let mut left = *budget;
        let mut total = self.words;
        let mut references = self.references;
        let mut binary_words = self.binary_words;
        let mut cur = self.cursor.next;
        let mut siblings = self.cursor.siblings;
        let literals = &self.literals;
        let stack = &mut self.cursor.stack;

        if siblings.len() >= WRITE_SEGMENT && left >= WRITE_SEGMENT {
            // A wide tuple or map can leave a long suffix after a turn.
            // The skipped fields are shareable and require no allocation.
            let skipped = skip_immediate_prefix(siblings, left);
            siblings = &siblings[skipped..];
            left -= skipped;
        }
        if core::mem::take(&mut self.copy_literal_tuple) && cur.is_tuple() && !literals.needs_copy(cur) {
            // An ETS caller may need a mutable outer tuple of a literal term.
            let header = cur.header();
            total += 1 + header_arity(header);
            if total > self.limit {
                *budget = left - 1;
                return self.refuse();
            }
            siblings = boxed_children(cur, header);
            cur = Eterm::NIL;
        }

        // This is the depth-first order of size_walk. Each iteration visits a
        // term or skips a shareable slot. The live sibling slice and stack are
        // kept for the next turn, including a suffix of a wide tuple or map.
        let mut ready = false;
        while left != 0 {
            left -= 1;
            if literals.needs_copy(cur) {
                if cur.is_cons() {
                    total += 2;
                    if total > self.limit {
                        *budget = left;
                        return self.refuse();
                    }
                    let head = cur.head();
                    let tail = cur.tail();
                    if literals.needs_copy(head) {
                        if tail.is_cons() || tail.is_boxed() {
                            if !siblings.is_empty() {
                                stack.push(SizeFrame::Children(siblings));
                                siblings = &[];
                            }
                            stack.push(SizeFrame::Term(tail));
                        }
                        cur = head;
                    } else {
                        cur = tail;
                    }
                    continue;
                }
                let header = cur.header();
                let words = 1 + header_arity(header);
                if words > self.limit - total {
                    *budget = left;
                    return self.refuse();
                }
                total += words;
                if is_offheap_subtag(header_subtag(header)) {
                    references += 1;
                    binary_words = binary_words.saturating_add(unsafe { offheap_binary_words(cur.boxed_ptr()) });
                }
                let children = boxed_children(cur, header);
                // Immediate fields have no descendants. Charge for all of
                // them before advancing to the next sibling.
                let immediate = match children {
                    [a, b] => Eterm(a & b).is_immed(),
                    [a, b, c] => Eterm(a & b & c).is_immed(),
                    [a, b, c, d] => Eterm(a & b & c & d).is_immed(),
                    _ => false,
                };
                if immediate && left >= children.len() {
                    left -= children.len();
                } else if let Some((&first, rest)) = children.split_first() {
                    if !rest.is_empty() {
                        if !siblings.is_empty() {
                            stack.push(SizeFrame::Children(siblings));
                        }
                        siblings = rest;
                    }
                    cur = Eterm(first);
                    continue;
                }
            }
            if siblings.is_empty() {
                match stack.pop() {
                    Some(SizeFrame::Term(next)) => {
                        cur = next;
                        continue;
                    }
                    Some(SizeFrame::Children(next)) => siblings = next,
                    None => {
                        ready = true;
                        break;
                    }
                }
            }
            cur = Eterm(siblings[0]);
            siblings = &siblings[1..];
        }
        *budget = left;
        self.words = total;
        self.references = references;
        self.binary_words = binary_words;
        self.cursor.next = cur;
        self.cursor.siblings = siblings;
        self.sizing = !ready;
        if ready { CopyStep::Ready } else { CopyStep::Pending }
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
            size_of::<ManyMso>().saturating_add(self.references.saturating_mul(size_of::<*mut u64>()))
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
        let start = frag.alloc_words(self.words);
        self.write = WriteCursor {
            scan: start,
            cur: start,
            end: unsafe { start.add(self.words) },
            ..WriteCursor::default()
        };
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
        let scope = scope::running();
        let frag = &mut self.output.frag;
        if self.words != 0 && self.write.payload.is_none()
            && self.write.scan == self.write.cur && self.write.cur != self.write.end
        {
            self.output.term = self.write.start(self.root, frag, budget);
        }
        while *budget != 0 {
            // Let a stopping Scope reclaim the private output, even if the
            // scheduler turn still has work left.
            if scope.is_some_and(|scope| scope.is_ending()) {
                return CopyStep::Pending;
            }
            if self.write.payload.is_some() {
                self.write.write_payload(frag, budget);
                continue;
            }
            if self.write.cur == self.write.end {
                // The exact size accounts for every copied term. Once the last
                // object is initialized, any unvisited fields can stay shared.
                if self.cursor.stack.release_block() {
                    *budget -= 1;
                    continue;
                }
                return CopyStep::Ready;
            }
            debug_assert!(self.write.scan < self.write.cur);
            if self.write.children.is_none() && *budget > WRITE_SEGMENT {
                if self.write.flat_spine(budget, &self.literals) {
                    continue;
                }
                let before = self.write.scan;
                if self.references == 0 {
                    self.write.segment::<false>(budget, &self.literals, frag);
                } else {
                    self.write.segment::<true>(budget, &self.literals, frag);
                }
                if self.write.scan != before {
                    continue;
                }
            }
            if *budget > WRITE_SEGMENT {
                let further = if self.references == 0 {
                    self.write.fields::<false>(budget, &self.literals, frag)
                } else {
                    self.write.fields::<true>(budget, &self.literals, frag)
                };
                if further {
                    continue;
                }
            }
            let span = (*budget).min(WRITE_SEGMENT);
            let mut left = span;
            self.write.scan_object(&mut left, &self.literals, frag);
            *budget -= span - left;
        }
        CopyStep::Pending
    }

    /// Takes the completed output.
    pub(crate) fn finish(self) -> OwnedTerm {
        assert!(
            !self.sizing && !self.refused && self.cleanup.is_none()
                && self.write.cur == self.write.end && self.write.payload.is_none()
                && self.cursor.siblings.is_empty() && self.cursor.stack.is_empty()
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
    fn cooperative_copy_charges_short_immediate_ranges_at_every_budget() {
        let mut source = HeapFrag::new();
        let pair = make_tuple(&mut source, &[Eterm::TRUE; 2]);
        let triple = make_tuple(&mut source, &[Eterm::FALSE; 3]);
        let quad = make_tuple(&mut source, &[Eterm::NIL; 4]);
        let root = make_tuple(&mut source, &[pair, triple, quad]);
        let words = size_of_term(root);
        let visits = 1 + (1 + 2) + (1 + 3) + (1 + 4);

        for allowance in 1..=6 {
            let mut copy = unsafe { TermCopy::new(root, false) };
            let mut visited = 0;
            loop {
                let mut budget = allowance;
                let result = copy.count(&mut budget);
                visited += allowance - budget;
                if result == CopyStep::Ready {
                    break;
                }
                assert_eq!(result, CopyStep::Pending);
                assert_eq!(budget, 0);
                assert!(visited < visits);
            }
            assert_eq!(visited, visits);
            assert_eq!(copy.words(), words);
        }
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
            let mut budget = match slice % 7 {
                3 => 257,
                5 => 1021,
                _ => 1 + slice % 113,
            };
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
    fn cooperative_copy_reserves_one_span_for_repeated_and_wide_boxes() {
        let mut src = HeapFrag::new();
        let empty = make_tuple(&mut src, &[]);
        let at_limit = make_tuple(&mut src, &[empty; WRITE_SEGMENT - 1]);
        let over_limit = make_tuple(&mut src, &[empty; WRITE_SEGMENT]);
        let repeated = make_tuple(&mut src, &[at_limit, over_limit, empty]);
        let root = make_tuple(&mut src, &[repeated; 512]);

        // drive alternates tiny and full sections. Each section asserts its
        // reservation against the number of words actually written.
        let copy = drive(root, false).finish();
        let direct = OwnedTerm::copy_of(root);
        assert!(term::eq_exact(copy.term, direct.term));
        assert_eq!(copy.frag.used_words(), direct.frag.used_words());
        assert_eq!(copy.frag.allocated_bytes(), direct.frag.allocated_bytes());
    }

    #[test]
    fn cooperative_copy_goes_through_all_but_leaves_behind_a_wide_object() {
        let mut src = HeapFrag::new();
        let [one, two] = [1, 2].map(Eterm::small);
        let nested = make_tuple(&mut src, &[one, two]);
        let children = [
            make_float(&mut src, 1.5),
            make_binary(&mut src, &[3; 200]),
            make_cons(&mut src, nested, Eterm::NIL),
            make_cons(&mut src, one, nested),
            make_tuple(&mut src, &[one, two, one, nested]),
            make_tuple(&mut src, &[one; 5]),
            make_tuple(&mut src, &[nested; WRITE_SEGMENT + 9]),
        ];
        // Leaves only, and each of the others at the start, in the midst and at the end.
        let others = children.into_iter().map(Some).chain([None]);
        for (other, at) in others.flat_map(|other| [0, 700, 999].map(|at| (other, at))) {
            let mut fields: Vec<_> = (0..1000)
                .map(|i| match i % 4 {
                    0 => Eterm::small(i),
                    1 => make_cons(&mut src, Eterm::small(i), Eterm::NIL),
                    n => make_tuple(&mut src, &vec![Eterm::small(i); n as usize]),
                })
                .collect();
            if let Some(other) = other {
                fields[at] = other;
            }
            let wide = make_tuple(&mut src, &fields);
            // The last has something behind it already when the scan comes to it.
            let beside = make_tuple(&mut src, &[wide, nested]);
            for root in [wide, beside] {
                let direct = OwnedTerm::copy_of(root);
                for turn in [WRITE_SEGMENT + 1, 1000, 1 << 20] {
                    let mut copy = unsafe { TermCopy::new(root, false) };
                    while copy.step(&mut { turn }) == CopyStep::Pending {}
                    let copy = copy.finish();
                    assert!(term::eq_exact(copy.term, direct.term));
                    assert_eq!(copy.frag.used_words(), direct.frag.used_words());
                }
                assert!(term::eq_exact(drive(root, false).finish().term, direct.term));
            }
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
        let record = crate::record::make(&mut nif, key, key, true, &[key], &[small]);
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
