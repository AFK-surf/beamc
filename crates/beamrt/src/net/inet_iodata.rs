use crate::{binary, term::InlineStack, Eterm};
use std::io::IoSlice;

// Keep the common header and binary body on the stack. Larger or unaligned
// iodata uses the same general flattening path as other port kinds.
const SEGMENTS: usize = 16;
pub(super) const VECTOR_COUNT: usize = SEGMENTS + 1;
pub(super) type Vectors<'a> = [IoSlice<'a>; VECTOR_COUNT];

#[derive(Clone, Copy)]
enum Segment<'a> {
    Bytes(&'a [u8]),
    Byte(u8),
}

impl Segment<'_> {
    fn as_slice(&self) -> &[u8] {
        match self {
            Self::Bytes(bytes) => bytes,
            Self::Byte(byte) => std::slice::from_ref(byte),
        }
    }
}

/// The BEAM input stays live in the calling process for this command.
/// No borrowed segment may be retained by a driver or poller.
pub(super) struct Iodata<'a> {
    segments: [Segment<'a>; SEGMENTS],
    used: usize,
    pub(super) len: usize,
}

impl<'a> Iodata<'a> {
    fn new() -> Self {
        Self {
            segments: [Segment::Bytes(&[]); SEGMENTS],
            used: 0,
            len: 0,
        }
    }

    pub(super) fn contiguous(bytes: &'a [u8]) -> Self {
        let mut data = Self::new();
        data.segments[0] = Segment::Bytes(bytes);
        data.used = 1;
        data.len = bytes.len();
        data
    }

    fn push(&mut self, segment: Segment<'a>) -> Option<()> {
        let len = segment.as_slice().len();
        if len != 0 {
            *self.segments.get_mut(self.used)? = segment;
            self.used += 1;
            self.len = self.len.checked_add(len)?;
        }
        Some(())
    }

    pub(super) fn borrow(mut term: Eterm) -> Option<Self> {
        let mut out = Self::new();
        let mut tails = InlineStack::new();
        loop {
            while term.is_cons() {
                let head = term.head();
                term = term.tail();
                if let Some(byte) = head.as_small() {
                    out.push(Segment::Byte(u8::try_from(byte).ok()?))?;
                } else if !head.is_nil() {
                    if !term.is_nil() {
                        tails.push(term);
                    }
                    term = head;
                }
            }
            if !term.is_nil() {
                if !term.is_binary() {
                    return None;
                }
                out.push(Segment::Bytes(binary::as_bytes(term)?))?;
            }
            let Some(next) = tails.pop() else {
                return Some(out);
            };
            term = next;
        }
    }

    fn after(&self, mut skip: usize) -> impl Iterator<Item = &[u8]> {
        self.segments[..self.used].iter().filter_map(move |segment| {
            let slice = segment.as_slice();
            let consumed = skip.min(slice.len());
            skip -= consumed;
            (consumed < slice.len()).then_some(&slice[consumed..])
        })
    }

    pub(super) fn copy_at(&self, offset: usize, mut to: &mut [u8]) -> Option<()> {
        for slice in self.after(offset) {
            let n = slice.len().min(to.len());
            to[..n].copy_from_slice(&slice[..n]);
            to = &mut to[n..];
            if to.is_empty() {
                break;
            }
        }
        to.is_empty().then_some(())
    }

    pub(super) fn vectors<'b>(
        &'b self,
        offset: usize,
        prefix: &'b [u8],
        out: &mut Vectors<'b>,
    ) -> usize {
        let mut len = 0;
        if !prefix.is_empty() {
            out[0] = IoSlice::new(prefix);
            len += 1;
        }
        for slice in self.after(offset) {
            out[len] = IoSlice::new(slice);
            len += 1;
        }
        len
    }
}
