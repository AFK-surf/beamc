//! Bounded zlib compression and decompression for ETF tag 80.

use zlib_rs::{DeflateConfig, Inflate, InflateError, InflateFlush, ReturnCode, Status};

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ZError {
    Header,
    Truncated,
    BadBlock,
    BadCode,
    BadDistance,
    Checksum,
    TooLarge,
}

pub fn adler32(data: &[u8]) -> u32 {
    zlib_rs::adler32::adler32(1, data)
}

/// Raw DEFLATE decode. Returns the output and the number of input bytes consumed.
pub fn inflate_raw(input: &[u8], limit: usize) -> Result<(Vec<u8>, usize), ZError> {
    inflate_stream(input, limit, false)
}

/// zlib-wrapped inflate with Adler-32 verification. `limit` bounds the output size.
pub fn inflate(input: &[u8], limit: usize) -> Result<Vec<u8>, ZError> {
    if input.len() < 6 {
        return Err(ZError::Truncated);
    }
    inflate_stream(input, limit, true).map(|(out, _)| out)
}

pub(crate) struct Inflater {
    stream: Inflate,
    out: Vec<u8>,
    limit: usize,
}

impl Inflater {
    /// Bytes of the output so far.
    pub(crate) fn held(&self) -> usize {
        self.out.capacity()
    }

    pub(crate) fn new(limit: usize, wrapped: bool) -> Self {
        Self {
            stream: Inflate::new(wrapped, 15),
            out: Vec::new(),
            limit,
        }
    }

    pub(crate) fn step(&mut self, input: &[u8]) -> Result<bool, ZError> {
        let read = self.stream.total_in() as usize;
        // One extra byte lets an exact-size stream consume its trailer.
        let mut chunk = [0; 8192];
        let room = (self.limit - self.out.len())
            .saturating_add(1)
            .min(chunk.len());
        let input_end = read.saturating_add(8192).min(input.len());
        let status = self
            .stream
            .decompress(
                &input[read..input_end],
                &mut chunk[..room],
                InflateFlush::NoFlush,
            )
            .map_err(|err| inflate_error(&self.stream, err))?;
        let written = self.stream.total_out() as usize - self.out.len();
        if written > self.limit - self.out.len() {
            return Err(ZError::TooLarge);
        }
        self.out
            .try_reserve(written)
            .map_err(|_| ZError::TooLarge)?;
        self.out.extend_from_slice(&chunk[..written]);
        if status == Status::StreamEnd {
            return Ok(true);
        }
        if self.stream.total_in() as usize == read && written == 0 {
            return Err(ZError::Truncated);
        }
        Ok(false)
    }

    pub(crate) fn finish(self) -> (Vec<u8>, usize) {
        (self.out, self.stream.total_in() as usize)
    }
}

fn inflate_stream(input: &[u8], limit: usize, wrapped: bool) -> Result<(Vec<u8>, usize), ZError> {
    let mut stream = Inflater::new(limit, wrapped);
    while !stream.step(input)? {}
    Ok(stream.finish())
}

pub(crate) struct Deflater {
    stream: zlib_rs::Deflate,
    out: Vec<u8>,
}

impl Deflater {
    /// Bytes of the output so far.
    pub(crate) fn held(&self) -> usize {
        self.out.capacity()
    }

    pub(crate) fn new(prefix: &[u8]) -> Self {
        Self {
            stream: zlib_rs::Deflate::new_with_config(DeflateConfig::default()),
            out: prefix.to_vec(),
        }
    }

    pub(crate) fn step(&mut self, input: &[u8]) -> Result<bool, ZError> {
        use zlib_rs::DeflateFlush;
        let start = self.stream.total_in() as usize;
        let end = (start + 8192).min(input.len());
        let mut chunk = [0; 8192];
        let flush = if end == input.len() {
            DeflateFlush::Finish
        } else {
            DeflateFlush::NoFlush
        };
        let before = self.stream.total_out();
        let status = self
            .stream
            .compress(&input[start..end], &mut chunk, flush)
            .map_err(|_| ZError::TooLarge)?;
        let written = (self.stream.total_out() - before) as usize;
        self.out
            .try_reserve(written)
            .map_err(|_| ZError::TooLarge)?;
        self.out.extend_from_slice(&chunk[..written]);
        if status == Status::StreamEnd {
            return Ok(true);
        }
        if self.stream.total_in() as usize == start && written == 0 {
            return Err(ZError::TooLarge);
        }
        Ok(false)
    }

    pub(crate) fn finish(self) -> Vec<u8> {
        self.out
    }
}

fn inflate_error(stream: &Inflate, error: InflateError) -> ZError {
    match error {
        InflateError::NeedDict { .. } => ZError::Header,
        InflateError::MemError => ZError::TooLarge,
        _ => match stream.error_message() {
            Some(
                "incorrect header check" | "unknown compression method" | "invalid window size",
            ) => ZError::Header,
            Some("incorrect data check") => ZError::Checksum,
            Some(
                "invalid distance code"
                | "invalid distance too far back"
                | "invalid distance code too far back",
            ) => ZError::BadDistance,
            Some("invalid literal/length code" | "invalid code lengths set") => ZError::BadCode,
            _ => ZError::BadBlock,
        },
    }
}

/// zlib-wrapped DEFLATE using zlib's default compression level.
pub fn deflate(data: &[u8]) -> Result<Vec<u8>, ZError> {
    let bound = zlib_rs::compress_bound(data.len());
    let mut out = Vec::new();
    out.try_reserve_exact(bound).map_err(|_| ZError::TooLarge)?;
    out.resize(bound, 0);
    let (bytes, status) = zlib_rs::compress_slice(&mut out, data, DeflateConfig::default());
    let len = bytes.len();
    if status != ReturnCode::Ok {
        return Err(ZError::TooLarge);
    }
    out.truncate(len);
    Ok(out)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn roundtrip() {
        let mut data = Vec::new();
        for i in 0..20000u32 {
            data.extend_from_slice(format!("term-{} ", i % 97).as_bytes());
        }
        let z = deflate(&data).unwrap();
        assert!(z.len() < data.len() / 4);
        assert_eq!(inflate(&z, usize::MAX).unwrap(), data);
        assert_eq!(inflate(&z, data.len()).unwrap(), data);
        assert_eq!(inflate(&z, data.len() - 1), Err(ZError::TooLarge));
        assert_eq!(inflate(&deflate(b"").unwrap(), 0).unwrap(), b"");
    }

    #[test]
    fn validates_stream_end_and_checksum() {
        let data = [b'a'; 8192];
        let mut z = deflate(&data).unwrap();
        let len = z.len();
        for end in 0..len {
            assert_eq!(inflate(&z[..end], data.len()), Err(ZError::Truncated));
        }
        z.extend_from_slice(b"trailing");
        assert_eq!(inflate(&z, data.len()).unwrap(), data);
        let (raw, used) = inflate_raw(&z[2..], data.len()).unwrap();
        assert_eq!(raw, data);
        assert_eq!(used, len - 6);

        z[len - 1] ^= 1;
        assert_eq!(inflate(&z, data.len()), Err(ZError::Checksum));
        assert_eq!(inflate(&[0; 6], 0), Err(ZError::Header));
    }
}
