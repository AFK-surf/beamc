//! Wire protocol used by OTP's `ram_file` front end.

use crate::{heap, term::Eterm};

pub(super) const NAME: &str = "ram_file_drv";

const OPEN: u8 = 1;
const READ: u8 = 2;
const SEEK: u8 = 3;
const WRITE: u8 = 4;
const SYNC: u8 = 9;
const TRUNCATE: u8 = 14;
const PREAD: u8 = 17;
const PWRITE: u8 = 18;
const DATASYNC: u8 = 19;
const GET: u8 = 30;
const SIZE: u8 = 37;
const ADVISE: u8 = 38;
const ALLOCATE: u8 = 39;

const READ_MODE: u32 = 1;
const WRITE_MODE: u32 = 2;
const INVALID: &[u8] = b"einval";
const BAD_FD: &[u8] = b"ebadf";

type Result<T> = std::result::Result<T, &'static [u8]>;

#[derive(Default)]
pub(super) struct RamFile {
    data: Vec<u8>,
    cursor: usize,
    mode: u32,
}

pub(super) enum Reply<'a> {
    Ok,
    Error(&'static [u8]),
    Number(u32),
    Data(&'a [u8]),
}

impl RamFile {
    pub(super) fn command(&mut self, bytes: &[u8]) -> Option<Reply<'_>> {
        let (&opcode, args) = bytes.split_first()?;
        let reply = match opcode {
            OPEN => self.open(args),
            READ | PREAD => self.read(opcode, args),
            SEEK => self.seek(args),
            WRITE | PWRITE => self.write(opcode, args),
            TRUNCATE => self.truncate(),
            GET => Ok(Reply::Data(&self.data)),
            SIZE => Ok(Reply::Number(self.data.len() as u32)),
            SYNC | DATASYNC | ADVISE | ALLOCATE => {
                if self.mode == 0 {
                    Err(BAD_FD)
                } else {
                    Ok(Reply::Ok)
                }
            }
            _ => return None,
        };
        Some(reply.unwrap_or_else(Reply::Error))
    }

    fn open(&mut self, args: &[u8]) -> Result<Reply<'_>> {
        let (mode, data) = word(args)?;
        let mut contents = Vec::new();
        contents
            .try_reserve_exact(data.len())
            .map_err(|_| &b"enomem"[..])?;
        contents.extend_from_slice(data);
        self.data = contents;
        self.mode = mode as u32;
        self.cursor = 0;
        Ok(Reply::Number(0))
    }

    fn position<'a>(&self, positioned: bool, args: &'a [u8]) -> Result<(usize, &'a [u8])> {
        if !positioned {
            return Ok((self.cursor, args));
        }
        let (offset, rest) = word(args)?;
        Ok((usize::try_from(offset).map_err(|_| INVALID)?, rest))
    }

    fn read(&mut self, opcode: u8, args: &[u8]) -> Result<Reply<'_>> {
        let (offset, rest) = self.position(opcode == PREAD, args)?;
        if self.mode & READ_MODE == 0 {
            return Err(BAD_FD);
        }
        let (count, _) = word(rest)?;
        let count = usize::try_from(count).map_err(|_| INVALID)?;
        let start = offset.min(self.data.len());
        let count = count.min(self.data.len() - start);
        if opcode == READ {
            self.cursor += count;
        }
        Ok(Reply::Data(&self.data[start..start + count]))
    }

    fn seek(&mut self, args: &[u8]) -> Result<Reply<'_>> {
        let (offset, rest) = word(args)?;
        let (origin, _) = word(rest)?;
        if self.mode == 0 {
            return Err(BAD_FD);
        }
        let base = match origin {
            0 => 0,
            1 => self.cursor,
            2 => self.data.len(),
            _ => return Err(INVALID),
        };
        self.cursor = base.checked_add_signed(offset as isize).ok_or(INVALID)?;
        Ok(Reply::Number(self.cursor as u32))
    }

    fn write(&mut self, opcode: u8, args: &[u8]) -> Result<Reply<'_>> {
        let (offset, data) = self.position(opcode == PWRITE, args)?;
        if self.mode & WRITE_MODE == 0 {
            return Err(BAD_FD);
        }
        let end = offset.checked_add(data.len()).ok_or(INVALID)?;
        if end > self.data.len() {
            self.resize(end)?;
        }
        self.data[offset..end].copy_from_slice(data);
        if opcode == WRITE {
            self.cursor = end;
        }
        Ok(Reply::Number(data.len() as u32))
    }

    fn truncate(&mut self) -> Result<Reply<'_>> {
        if self.mode & WRITE_MODE == 0 {
            return Err(b"eacces");
        }
        self.resize(self.cursor)?;
        Ok(Reply::Ok)
    }

    fn resize(&mut self, size: usize) -> Result<()> {
        self.data
            .try_reserve(size.saturating_sub(self.data.len()))
            .map_err(|_| &b"enomem"[..])?;
        self.data.resize(size, 0);
        Ok(())
    }
}

fn word(bytes: &[u8]) -> Result<(i32, &[u8])> {
    let (word, rest) = bytes.split_first_chunk::<4>().ok_or(INVALID)?;
    Ok((i32::from_be_bytes(*word), rest))
}

impl Reply<'_> {
    pub(super) fn encode(&self, heap: &mut heap::HeapFrag, binary: bool) -> (Eterm, usize) {
        let (tag, data, size) = match self {
            Self::Ok => (0, Eterm::NIL, 1),
            Self::Error(error) => (1, heap::make_bytelist(heap, error), 1 + error.len()),
            Self::Number(n) => (3, heap::make_bytelist(heap, &n.to_be_bytes()), 5),
            Self::Data(bytes) => {
                let tail = if binary {
                    heap::make_binary(heap, bytes)
                } else {
                    heap::make_bytelist(heap, bytes)
                };
                let mut length = tail;
                for byte in (bytes.len() as u32).to_be_bytes().into_iter().rev() {
                    length = heap::make_cons(heap, Eterm::small(i64::from(byte)), length);
                }
                (2, length, 5 + bytes.len())
            }
        };
        (heap::make_cons(heap, Eterm::small(tag), data), size)
    }
}
