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

fn inflate_stream(input: &[u8], limit: usize, wrapped: bool) -> Result<(Vec<u8>, usize), ZError> {
    let mut stream = Inflate::new(wrapped, 15);
    let mut out = Vec::new();
    let mut chunk = [0; 8192];
    loop {
        let read = stream.total_in() as usize;
        // One extra byte distinguishes an exact-size stream needing its trailer
        // consumed from a stream that would exceed the limit.
        let room = (limit - out.len()).saturating_add(1).min(chunk.len());
        let status = stream
            .decompress(&input[read..], &mut chunk[..room], InflateFlush::NoFlush)
            .map_err(|err| inflate_error(&stream, err))?;
        let written = stream.total_out() as usize - out.len();
        if written > limit - out.len() {
            return Err(ZError::TooLarge);
        }
        let required = out.len() + written;
        if required > out.capacity() {
            let capacity = out.capacity().saturating_mul(2).max(required).min(limit);
            out.try_reserve_exact(capacity - out.len())
                .map_err(|_| ZError::TooLarge)?;
        }
        out.extend_from_slice(&chunk[..written]);
        let consumed = stream.total_in() as usize;
        if status == Status::StreamEnd {
            return Ok((out, consumed));
        }
        if consumed == read && written == 0 {
            return Err(ZError::Truncated);
        }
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
