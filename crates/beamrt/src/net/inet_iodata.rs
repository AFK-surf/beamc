use crate::{binary, term::InlineStack, Eterm};
use std::io::IoSlice;
use std::mem::MaybeUninit;

// Keep the common header and batched small-binary payloads on the OS stack so
// multi-frame iolists pack in one pass into a single contiguous `IoSlice`
// without aborting into a second-pass heap `flatten_iolist`.
const SEGMENTS: usize = 16;
const SMALL_SEGMENT: usize = 256;
pub(super) const PACKED_BYTES: usize = 6144;
pub(super) const VECTOR_COUNT: usize = SEGMENTS + 1;
pub(super) type Vectors<'a> = [IoSlice<'a>; VECTOR_COUNT];

#[derive(Clone, Copy)]
enum Segment<'a> {
    Bytes(&'a [u8]),
    Packed { start: u16, end: u16 },
}

/// The BEAM input stays live in the calling process for this command.
/// No borrowed segment may be retained by a driver or poller.
pub(super) struct Iodata<'a> {
    segments: [Segment<'a>; SEGMENTS],
    packed: &'a [u8],
    used: usize,
    pub(super) len: usize,
}

impl<'a> Iodata<'a> {
    fn new() -> Self {
        Self {
            segments: [Segment::Bytes(&[]); SEGMENTS],
            packed: &[],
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

    fn push(&mut self, segment: Segment<'a>, len: usize) -> Option<()> {
        *self.segments.get_mut(self.used)? = segment;
        self.used += 1;
        self.len = self.len.checked_add(len)?;
        Some(())
    }

    fn pack(
        &mut self,
        scratch: &mut [MaybeUninit<u8>; PACKED_BYTES],
        initialized: &mut usize,
        bytes: &[u8],
    ) -> Option<()> {
        let start = *initialized;
        let end = start + bytes.len();
        let dest = scratch.get_mut(start..end)?;
        let end_index = end as u16;
        if let Some(Segment::Packed { end, .. }) = self.segments[..self.used].last_mut() {
            *end = end_index;
            self.len = self.len.checked_add(bytes.len())?;
        } else {
            self.push(
                Segment::Packed {
                    start: start as u16,
                    end: end_index,
                },
                bytes.len(),
            )?;
        }
        // SAFETY: dest is in scratch and exactly as long as bytes. The input
        // comes from the caller's term or the current byte, outside scratch.
        unsafe {
            std::ptr::copy_nonoverlapping(bytes.as_ptr(), dest.as_mut_ptr().cast(), bytes.len())
        };
        *initialized = end;
        Some(())
    }

    pub(super) fn borrow(
        mut term: Eterm,
        scratch: &'a mut [MaybeUninit<u8>; PACKED_BYTES],
    ) -> Option<Self> {
        let mut out = Self::new();
        let mut initialized = 0;
        let mut tails = InlineStack::new();
        loop {
            while term.is_cons() {
                let head = term.head();
                term = term.tail();
                if let Some(byte) = head.as_small() {
                    out.pack(scratch, &mut initialized, &[u8::try_from(byte).ok()?])?;
                } else if !head.is_nil() {
                    if !term.is_nil() {
                        tails.push(term).ok()?;
                    }
                    term = head;
                }
            }
            if !term.is_nil() {
                if !term.is_binary() {
                    return None;
                }
                let bytes = binary::as_bytes(term)?;
                if !bytes.is_empty() {
                    if bytes.len() <= SMALL_SEGMENT && initialized + bytes.len() <= scratch.len() {
                        out.pack(scratch, &mut initialized, bytes)?;
                    } else {
                        out.push(Segment::Bytes(bytes), bytes.len())?;
                    }
                }
            }
            let Some(next) = tails.pop() else {
                // SAFETY: pack writes each contiguous range before advancing
                // initialized and no segment addresses the untouched suffix.
                out.packed =
                    unsafe { std::slice::from_raw_parts(scratch.as_ptr().cast(), initialized) };
                return Some(out);
            };
            term = next;
        }
    }

    fn after(&self, mut skip: usize) -> impl Iterator<Item = &[u8]> {
        self.segments[..self.used]
            .iter()
            .filter_map(move |segment| {
                let slice = match *segment {
                    Segment::Bytes(bytes) => bytes,
                    Segment::Packed { start, end } => {
                        &self.packed[usize::from(start)..usize::from(end)]
                    }
                };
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

#[cfg(test)]
mod tests {
    use super::*;
    use crate::heap::{self, HeapFrag};

    #[test]
    fn packs_fragmented_headers_without_copying_the_body() {
        let mut heap = HeapFrag::new();
        let name = heap::make_binary(&mut heap, b"x-cache");
        let separator = heap::make_binary(&mut heap, b": ");
        let value = heap::make_binary(&mut heap, b"hit\r");
        let header = heap::make_list(&mut heap, &[name, separator, value, Eterm::small(10)]);
        let headers = heap::make_list(&mut heap, &[header; 10]);
        let body = heap::make_binary(&mut heap, &[b'x'; 2048]);
        let input = heap::make_list(&mut heap, &[headers, body]);
        let reference = binary::as_bytes(body).unwrap();
        let mut scratch = [MaybeUninit::uninit(); PACKED_BYTES];
        let data = Iodata::borrow(input, &mut scratch).unwrap();
        let mut vectors = [IoSlice::new(&[]); VECTOR_COUNT];
        assert_eq!(data.vectors(0, &[], &mut vectors), 2);
        assert_eq!(&*vectors[0], b"x-cache: hit\r\n".repeat(10));
        assert_eq!(vectors[1].as_ptr(), reference.as_ptr());
        let mut b = [0; 4];
        data.copy_at(vectors[0].len() - 2, &mut b).unwrap();
        assert_eq!(&b, b"\r\nxx");
    }

    #[test]
    fn retains_small_binary_slices_when_the_packing_buffer_is_full() {
        let mut heap = HeapFrag::new();
        let binary = heap::make_binary(&mut heap, &[b'h'; SMALL_SEGMENT]);
        let count = PACKED_BYTES / SMALL_SEGMENT + 1;
        let elems = vec![binary; count];
        let input = heap::make_list(&mut heap, &elems);
        let mut scratch = [MaybeUninit::uninit(); PACKED_BYTES];
        let data = Iodata::borrow(input, &mut scratch).unwrap();
        let mut vectors = [IoSlice::new(&[]); VECTOR_COUNT];
        assert_eq!(data.vectors(0, &[], &mut vectors), 2);
        assert_eq!(vectors[0].len(), PACKED_BYTES);
        assert_eq!(
            vectors[1].as_ptr(),
            binary::as_bytes(binary).unwrap().as_ptr()
        );
    }

    #[test]
    fn packs_batched_small_frames_into_single_contiguous_vector() {
        let mut heap = HeapFrag::new();
        let frame = heap::make_binary(&mut heap, &[b'm'; 60]);
        let elems = vec![frame; 64];
        let input = heap::make_list(&mut heap, &elems);
        let mut scratch = [MaybeUninit::uninit(); PACKED_BYTES];
        let data = Iodata::borrow(input, &mut scratch).unwrap();
        let mut vectors = [IoSlice::new(&[]); VECTOR_COUNT];
        assert_eq!(data.vectors(0, &[], &mut vectors), 1);
        assert_eq!(vectors[0].len(), 60 * 64);
    }
}
